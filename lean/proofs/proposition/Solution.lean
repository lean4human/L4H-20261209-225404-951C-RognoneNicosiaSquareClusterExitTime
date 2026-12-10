import Target

/-!
Disproof: the 11 by 11 square does not maximize the mean first exit time among connected
clusters of 121 sites.

The competitor is the lattice disk `x^2 + y^2 ≤ 37`, which has 121 sites and is connected.

* `rg_expected_of_certificate`: if `t` vanishes off `S`, satisfies `1 ≤ t ≤ 43` on `S` and the
  mean-value equation `t p = 1 + (average of t over the four neighbours)` on `S`, then `t` is the
  expected first exit time. The proof writes the exit distribution through the killed walk
  operator `P` and uses `P t ≤ (42/43) t`, so the tail `P^n t` decays geometrically.
* Integer certificates `rg_diskA / 68912213` and `rg_squareA / 1972460` satisfy these conditions,
  which the kernel checks site by site. Their sums give the mean exit times
  `198008236169 / 8338377773 ≈ 23.747` for the disk and `2811118983 / 119333830 ≈ 23.557` for the
  square, so the disk is strictly larger.

The certificates, the disk and the proof structure follow the frozen declaration
`D5.S3.StatisticalMechanics.RandomWalks.SquareClusterExitTimeRefutation.result` of
the-omega-institute/trureturing at commit b253d330cf4d798996da941c53ba792e34f46e40
(Apache License 2.0). Changes: stated against this topic's frozen definitions, the finite checks
run in the kernel and are split into smaller pieces.
-/

open Finset
open scoped Topology

/-- The killed walk operator: average over the four neighbours inside `S`, zero outside. -/
noncomputable def rg_killed (S : Finset (ℤ × ℤ)) :
    (ℤ × ℤ → ℝ) →ₗ[ℝ] (ℤ × ℤ → ℝ) where
  toFun f p := if p ∈ S then (∑ d : Fin 4, f (p + squareClusterStep d)) / 4 else 0
  map_add' f g := by
    funext p
    dsimp
    split_ifs <;> simp only [sum_add_distrib, add_div, add_zero]
  map_smul' c f := by
    funext p
    dsimp
    split_ifs <;> simp only [← mul_sum, mul_div_assoc, mul_zero]

/-- Indicator of `S`. -/
def rg_inside (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : ℝ := if p ∈ S then 1 else 0

theorem rg_exits_cons (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) (n : ℕ)
    (d : Fin 4) (w : Fin n → Fin 4) :
    squareClusterExits S p (Fin.cons d w) ↔
      p ∈ S ∧ squareClusterExits S (p + squareClusterStep d) w := by
  unfold squareClusterExits
  rw [Fin.forall_fin_succ]
  change ((p ∈ S ∧ ∀ j : Fin n, squareClusterPosition (p + squareClusterStep d) w j ∈ S) ∧
    squareClusterPosition (p + squareClusterStep d) w n ∉ S) ↔ _
  exact and_assoc

theorem rg_exit_prob_zero (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) :
    squareClusterExitProb S p 0 = 1 - rg_inside S p := by
  classical
  rw [squareClusterExitProb, natCast_card_filter]
  simp only [Finset.univ_unique, Finset.sum_singleton, pow_zero, div_one]
  have he : ∀ w : Fin 0 → Fin 4, squareClusterExits S p w ↔ p ∉ S := by
    intro w
    simp only [squareClusterExits, squareClusterPosition, IsEmpty.forall_iff, true_and]
  rw [he]
  by_cases hp : p ∈ S <;>
    simp only [rg_inside, hp, not_true_eq_false, ite_false, ite_true] <;> norm_num

theorem rg_exit_prob_succ (S : Finset (ℤ × ℤ)) (n : ℕ) :
    (fun p => squareClusterExitProb S p (n + 1)) =
      rg_killed S (fun p => squareClusterExitProb S p n) := by
  classical
  funext p
  simp only [squareClusterExitProb, natCast_card_filter]
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin 4).sum_comp, Fintype.sum_prod_type]
  change (∑ d : Fin 4, ∑ w : Fin n → Fin 4,
    if squareClusterExits S p (Fin.cons d w) then (1 : ℝ) else 0) / 4 ^ (n + 1) =
    if p ∈ S then
      (∑ d : Fin 4, (∑ w : Fin n → Fin 4,
        if squareClusterExits S (p + squareClusterStep d) w then (1 : ℝ) else 0) / 4 ^ n) / 4
    else 0
  simp_rw [rg_exits_cons]
  by_cases hp : p ∈ S
  · simp only [hp, true_and, ite_true, ← sum_div, pow_succ, div_div]
  · simp only [hp, false_and, ite_false, sum_const_zero, zero_div]

theorem rg_killed_mono (S : Finset (ℤ × ℤ)) : Monotone (rg_killed S) := by
  intro f g h p
  change (if p ∈ S then _ else 0) ≤ (if p ∈ S then _ else 0)
  split_ifs
  · exact div_le_div_of_nonneg_right (sum_le_sum fun d _ => h _) (by norm_num)
  · exact le_rfl

theorem rg_killed_one (S : Finset (ℤ × ℤ)) : rg_killed S (fun _ => 1) = rg_inside S := by
  funext p
  change (if p ∈ S then _ else _) = if p ∈ S then _ else _
  norm_num

theorem rg_expected_of_certificate (S : Finset (ℤ × ℤ)) (t : ℤ × ℤ → ℝ)
    (hz : ∀ p, p ∉ S → t p = 0)
    (hb : ∀ p ∈ S, 1 ≤ t p ∧ t p ≤ 43)
    (ht : ∀ p ∈ S, t p = 1 + (∑ d : Fin 4, t (p + squareClusterStep d)) / 4)
    (p : ℤ × ℤ) : squareClusterExpectedExit S p = t p := by
  classical
  let P := rg_killed S
  let r : ℝ := 42 / 43
  have hr : 0 ≤ r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  have hi : (0 : ℤ × ℤ → ℝ) ≤ rg_inside S := by
    intro q
    dsimp [rg_inside]
    split_ifs <;> norm_num
  have hit : rg_inside S ≤ t := by
    intro q
    change (if q ∈ S then 1 else 0) ≤ t q
    by_cases hq : q ∈ S
    · rw [ite_eq_left hq]
      exact (hb q hq).1
    · simp only [ite_eq_right hq, hz q hq, le_refl]
  have hcert : t = rg_inside S + P t := by
    funext q
    change t q = (if q ∈ S then 1 else 0) + (if q ∈ S then _ else 0)
    by_cases hq : q ∈ S
    · rw [ite_eq_left hq, ite_eq_left hq]
      exact ht q hq
    · rw [ite_eq_right hq, ite_eq_right hq, hz q hq, add_zero]
  have hcontract : P t ≤ r • t := by
    intro q
    change (if q ∈ S then _ else 0) ≤ r * t q
    by_cases hq : q ∈ S
    · rw [ite_eq_left hq]
      have h := ht q hq
      have h43 := (hb q hq).2
      dsimp [r]
      linarith
    · rw [ite_eq_right hq, hz q hq, mul_zero]
  have hm : ∀ n : ℕ, Monotone (P ^ n) := by
    intro n
    rw [Module.End.coe_pow]
    exact (rg_killed_mono S).iterate n
  have hdecay : ∀ n : ℕ, (P ^ n) t ≤ r ^ n • t := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply]
      calc
        (P ^ n) (P t) ≤ (P ^ n) (r • t) := hm n hcontract
        _ = r • (P ^ n) t := map_smul _ _ _
        _ ≤ r • (r ^ n • t) := by
          intro q
          exact mul_le_mul_of_nonneg_left (ih q) hr
        _ = r ^ (n + 1) • t := by rw [smul_smul, pow_succ']
  have he0 : (fun q => squareClusterExitProb S q 0) = (fun _ => 1) - rg_inside S := by
    funext q
    exact rg_exit_prob_zero S q
  have hed : ∀ n : ℕ, (fun q => squareClusterExitProb S q (n + 1)) =
      (P ^ n) (rg_inside S) - (P ^ (n + 1)) (rg_inside S) := by
    intro n
    induction n with
    | zero => rw [rg_exit_prob_succ, he0, map_sub, rg_killed_one]; simp [P]
    | succ n ih =>
      rw [rg_exit_prob_succ, ih, map_sub, pow_succ' (n := n + 1), pow_succ' (n := n)]
      rfl
  let a : ℕ → ℝ := fun n => (P ^ n) (rg_inside S) p
  let b : ℕ → ℝ := fun n => (P ^ n) t p
  have hab : ∀ n, 0 ≤ a n ∧ a n ≤ b n ∧ b n ≤ r ^ n * t p := by
    intro n
    refine ⟨?_, hm n hit p, hdecay n p⟩
    have h := hm n hi p
    simpa only [map_zero, Pi.zero_apply] using h
  have hab0 : ∀ n, 0 ≤ b n := fun n => (hab n).1.trans (hab n).2.1
  have hrec : ∀ n, a n = b n - b (n + 1) := by
    intro n
    have h := congrArg (fun f => (P ^ n) f p) hcert
    rw [map_add, ← Module.End.mul_apply, ← pow_succ] at h
    change b n = a n + b (n + 1) at h
    linarith
  have he : ∀ n, squareClusterExitProb S p (n + 1) = a n - a (n + 1) := by
    intro n
    exact congrArg (fun f => f p) (hed n)
  have hs : ∀ N : ℕ, (∑ n ∈ range N, a n) = t p - b N := by
    intro N
    simp_rw [hrec]
    rw [sum_range_sub']
    simp [b]
  have hpartial : ∀ N : ℕ, (∑ n ∈ range (N + 1), (n : ℝ) * squareClusterExitProb S p n) =
      t p - b N - (N : ℝ) * a N := by
    intro N
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    calc
      (∑ n ∈ range N, ((n + 1 : ℕ) : ℝ) * squareClusterExitProb S p (n + 1)) =
          ∑ n ∈ range N, (a n + ((n : ℝ) * a n - ((n + 1 : ℕ) : ℝ) * a (n + 1))) := by
        apply sum_congr rfl
        intro n _
        rw [he, Nat.cast_add, Nat.cast_one]
        ring
      _ = _ := by
        rw [sum_add_distrib, hs, sum_range_sub']
        simp only [Nat.cast_zero, zero_mul, zero_sub]
        ring
  have hb0 : Filter.Tendsto b Filter.atTop (𝓝 0) := by
    apply squeeze_zero hab0 (fun n => (hab n).2.2)
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).mul_const (t p)
  have hna0 : Filter.Tendsto (fun n : ℕ => (n : ℝ) * a n) Filter.atTop (𝓝 0) := by
    apply squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg n) (hab n).1)
      (fun n => mul_le_mul_of_nonneg_left ((hab n).2.1.trans (hab n).2.2)
        (Nat.cast_nonneg n))
    simpa only [zero_mul, mul_assoc] using
      (tendsto_self_mul_const_pow_of_lt_one hr hr1).mul_const (t p)
  have hnonneg : ∀ n : ℕ, 0 ≤ (n : ℝ) * squareClusterExitProb S p n := by
    intro n
    have h0 : 0 ≤ squareClusterExitProb S p n := by
      unfold squareClusterExitProb
      exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
    exact mul_nonneg (Nat.cast_nonneg n) h0
  apply HasSum.tsum_eq
  apply (hasSum_iff_tendsto_nat_of_nonneg hnonneg (t p)).2
  apply (Filter.tendsto_add_atTop_iff_nat 1).1
  simp_rw [hpartial]
  simpa only [sub_zero] using (tendsto_const_nhds.sub hb0).sub hna0

/-- The lattice disk `x^2 + y^2 ≤ 37`, with 121 sites. -/
def rg_disk : Finset (ℤ × ℤ) :=
  ((Icc (-6 : ℤ) 6) ×ˢ (Icc (-6 : ℤ) 6)).filter (fun p => p.1 ^ 2 + p.2 ^ 2 ≤ 37)

theorem rg_mem_disk (p : ℤ × ℤ) : p ∈ rg_disk ↔ p.1 ^ 2 + p.2 ^ 2 ≤ 37 := by
  change p ∈ ((Icc (-6 : ℤ) 6) ×ˢ (Icc (-6 : ℤ) 6)).filter _ ↔ _
  rw [mem_filter, mem_product, mem_Icc, mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, h⟩ <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]

/-- Orbit representative under the dihedral symmetries of the lattice. -/
def rg_orbit (p : ℤ × ℤ) : ℕ × ℕ :=
  (max p.1.natAbs p.2.natAbs, min p.1.natAbs p.2.natAbs)

def rg_diskNumerator (p : ℤ × ℤ) : ℤ :=
  match rg_orbit p with
  | (0, 0) => 2955311541 | (1, 0) => 2886399328 | (1, 1) => 2816841781
  | (2, 0) => 2680953357 | (2, 1) => 2609459808 | (2, 2) => 2396809064
  | (3, 0) => 2342845632 | (3, 1) => 2267586178 | (3, 2) => 2046333894
  | (3, 3) => 1689887568 | (4, 0) => 1879607963 | (4, 1) => 1796056526
  | (4, 2) => 1555403914 | (4, 3) => 1195616816 | (4, 4) => 666720621
  | (5, 0) => 1307824316 | (5, 1) => 1205979197 | (5, 2) => 907959568
  | (5, 3) => 594806309 | (6, 0) => 664082055 | (6, 1) => 536427526
  | _ => 0

def rg_squareNumerator (p : ℤ × ℤ) : ℤ :=
  match rg_orbit (p.1 - 5, p.2 - 5) with
  | (0, 0) => 83246922 | (1, 0) => 81274462 | (1, 1) => 79361003
  | (2, 0) => 75239080 | (2, 1) => 73502624 | (2, 2) => 68176671
  | (3, 0) => 64786770 | (3, 1) => 63343902 | (3, 2) => 58905798
  | (3, 3) => 51131799 | (4, 0) => 49330356 | (4, 1) => 48290576
  | (4, 2) => 45080980 | (4, 3) => 39412880 | (4, 4) => 30737643
  | (5, 0) => 28063662 | (5, 1) => 27517226 | (5, 2) => 25824826
  | (5, 3) => 22811258 | (5, 4) => 18117486 | (5, 5) => 11031203
  | _ => 0

/-- Disk certificate numerator, denominator `68912213`. -/
def rg_diskA (p : ℤ × ℤ) : ℤ :=
  if p.1 ^ 2 + p.2 ^ 2 ≤ 37 then rg_diskNumerator p else 0

/-- Square certificate numerator, denominator `1972460`. -/
def rg_squareA (p : ℤ × ℤ) : ℤ :=
  if 0 ≤ p.1 ∧ p.1 < 11 ∧ 0 ≤ p.2 ∧ p.2 < 11 then rg_squareNumerator p else 0

theorem rg_mem_square_eleven (p : ℤ × ℤ) :
    p ∈ squareClusterSquare 11 ↔ 0 ≤ p.1 ∧ p.1 < 11 ∧ 0 ≤ p.2 ∧ p.2 < 11 := by
  change p ∈ ((range 11) ×ˢ (range 11)).image _ ↔ _
  rw [mem_image]
  constructor
  · rintro ⟨⟨x, y⟩, h, rfl⟩
    obtain ⟨hx, hy⟩ := mem_product.mp h
    have hx : x < 11 := mem_range.mp hx
    have hy : y < 11 := mem_range.mp hy
    change 0 ≤ (x : ℤ) ∧ (x : ℤ) < 11 ∧ 0 ≤ (y : ℤ) ∧ (y : ℤ) < 11
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast hx,
      Int.natCast_nonneg _, by exact_mod_cast hy⟩
  · rintro ⟨hx0, hx, hy0, hy⟩
    refine ⟨(p.1.toNat, p.2.toNat), mem_product.mpr
      ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, ?_⟩
    exact Prod.ext (Int.toNat_of_nonneg hx0) (Int.toNat_of_nonneg hy0)

theorem rg_disk_card : rg_disk.card = 121 := by
  decide +kernel

theorem rg_disk_cert : ∀ p ∈ rg_disk, 68912213 ≤ rg_diskA p ∧ rg_diskA p ≤ 43 * 68912213 ∧
    4 * rg_diskA p = 4 * 68912213 + ∑ d : Fin 4, rg_diskA (p + squareClusterStep d) := by
  decide +kernel

theorem rg_disk_sum : (∑ p ∈ rg_disk, rg_diskA p) = 198008236169 := by
  decide +kernel

theorem rg_square_card : (squareClusterSquare 11).card = 121 := by
  decide +kernel

theorem rg_square_cert : ∀ p ∈ squareClusterSquare 11, 1972460 ≤ rg_squareA p ∧
    rg_squareA p ≤ 43 * 1972460 ∧
    4 * rg_squareA p = 4 * 1972460 + ∑ d : Fin 4, rg_squareA (p + squareClusterStep d) := by
  decide +kernel

theorem rg_square_sum : (∑ p ∈ squareClusterSquare 11, rg_squareA p) = 5622237966 := by
  decide +kernel

/-- One step towards the origin: first along `y` on the axis `x = 0`, otherwise along `x`. -/
def rg_parent (p : ℤ × ℤ) : ℤ × ℤ :=
  if p.1 = 0 then (0, p.2 - p.2.sign) else (p.1 - p.1.sign, p.2)

theorem rg_disk_parent : ∀ p ∈ rg_disk, p ≠ (0, 0) →
    rg_parent p ∈ rg_disk ∧
      (rg_parent p).1.natAbs + (rg_parent p).2.natAbs < p.1.natAbs + p.2.natAbs ∧
      squareClusterAdjacent rg_disk p (rg_parent p) ∧
      squareClusterAdjacent rg_disk (rg_parent p) p := by
  unfold squareClusterAdjacent
  decide +kernel

theorem rg_disk_connected : squareClusterConnected rg_disk := by
  have paths : ∀ n : ℕ, ∀ p ∈ rg_disk, p.1.natAbs + p.2.natAbs = n →
      Relation.ReflTransGen (squareClusterAdjacent rg_disk) p (0, 0) ∧
      Relation.ReflTransGen (squareClusterAdjacent rg_disk) (0, 0) p := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p hp hn
      by_cases h0 : p = (0, 0)
      · subst p
        exact ⟨.refl, .refl⟩
      · obtain ⟨hm, hlt, hpm, hmp⟩ := rg_disk_parent p hp h0
        obtain ⟨h1, h2⟩ := ih _ (hlt.trans_eq hn) (rg_parent p) hm rfl
        exact ⟨h1.head hpm, h2.tail hmp⟩
  intro p hp q hq
  exact (paths _ p hp rfl).1.trans (paths _ q hq rfl).2

theorem rg_integer_certificate (S : Finset (ℤ × ℤ)) (A : ℤ × ℤ → ℤ) (D : ℤ)
    (hD : 0 < D) (hz : ∀ p, p ∉ S → A p = 0)
    (hc : ∀ p ∈ S, D ≤ A p ∧ A p ≤ 43 * D ∧
      4 * A p = 4 * D + ∑ d : Fin 4, A (p + squareClusterStep d))
    (p : ℤ × ℤ) : squareClusterExpectedExit S p = (A p : ℝ) / D := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  apply rg_expected_of_certificate S (fun q => (A q : ℝ) / D) ?_ ?_ ?_ p
  · intro q hq
    rw [hz q hq, Int.cast_zero, zero_div]
  · intro q hq
    obtain ⟨hl, hu, _⟩ := hc q hq
    constructor
    · apply (le_div_iff₀ hDr).2
      simpa only [one_mul] using (show (D : ℝ) ≤ A q by exact_mod_cast hl)
    · apply (div_le_iff₀ hDr).2
      exact_mod_cast hu
  · intro q hq
    have h : (4 : ℝ) * (A q : ℝ) =
        4 * (D : ℝ) + ∑ d : Fin 4, (A (q + squareClusterStep d) : ℝ) := by
      exact_mod_cast (hc q hq).2.2
    rw [← sum_div]
    field_simp [ne_of_gt hDr]
    nlinarith

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  have hd : ∀ p ∈ rg_disk, squareClusterExpectedExit rg_disk p =
      (rg_diskA p : ℝ) / 68912213 := by
    intro p _
    apply rg_integer_certificate rg_disk rg_diskA 68912213 (by norm_num) ?_ rg_disk_cert p
    intro p hp
    exact ite_eq_right (fun h => hp ((rg_mem_disk p).2 h))
  have hq : ∀ p ∈ squareClusterSquare 11, squareClusterExpectedExit (squareClusterSquare 11) p =
      (rg_squareA p : ℝ) / 1972460 := by
    intro p _
    apply rg_integer_certificate (squareClusterSquare 11) rg_squareA 1972460 (by norm_num) ?_
      rg_square_cert p
    intro p hp
    exact ite_eq_right (fun h => hp ((rg_mem_square_eleven p).2 h))
  have hdm : squareClusterMeanExit rg_disk = (198008236169 : ℝ) / 8338377773 := by
    unfold squareClusterMeanExit
    rw [rg_disk_card]
    have hsum : (∑ p ∈ rg_disk, squareClusterExpectedExit rg_disk p) =
        ((∑ p ∈ rg_disk, rg_diskA p : ℤ) : ℝ) / 68912213 := by
      rw [Int.cast_sum, sum_div]
      exact sum_congr rfl hd
    rw [hsum, rg_disk_sum]
    norm_num
  have hqm : squareClusterMeanExit (squareClusterSquare 11) = (2811118983 : ℝ) / 119333830 := by
    unfold squareClusterMeanExit
    rw [rg_square_card]
    have hsum : (∑ p ∈ squareClusterSquare 11,
        squareClusterExpectedExit (squareClusterSquare 11) p) =
        ((∑ p ∈ squareClusterSquare 11, rg_squareA p : ℤ) : ℝ) / 1972460 := by
      rw [Int.cast_sum, sum_div]
      exact sum_congr rfl hq
    rw [hsum, rg_square_sum]
    norm_num
  intro h
  have hle := h 11 (by norm_num) rg_disk (by rw [rg_disk_card]; norm_num) rg_disk_connected
  rw [hdm, hqm] at hle
  norm_num at hle
