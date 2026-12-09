import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Normed

open Finset
open scoped Topology

/-- Unit coordinate steps. -/
def squareClusterStep : Fin 4 → ℤ × ℤ := ![(1, 0), (-1, 0), (0, 1), (0, -1)]

/-- The starting point plus the first `j` steps, truncated to the length of the word. -/
def squareClusterPosition (p : ℤ × ℤ) : {n : ℕ} → (Fin n → Fin 4) → ℕ → ℤ × ℤ
  | 0, _, _ => p
  | _ + 1, _, 0 => p
  | _ + 1, w, j + 1 => squareClusterPosition (p + squareClusterStep (w 0)) (Fin.tail w) j

/-- A word exits for the first time at its final position. -/
def squareClusterExits (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) {n : ℕ} (w : Fin n → Fin 4) : Prop :=
  (∀ j : Fin n, squareClusterPosition p w j ∈ S) ∧ squareClusterPosition p w n ∉ S

/-- The fraction of all length-`n` words whose first exit occurs at time `n`. -/
noncomputable def squareClusterExitProb (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) (n : ℕ) : ℝ := by
  classical
  exact ((univ.filter (squareClusterExits S p : (Fin n → Fin 4) → Prop)).card : ℝ) / 4 ^ n

/-- Expected first exit time, defined from its exit distribution. -/
noncomputable def squareClusterExpectedExit (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * squareClusterExitProb S p n

/-- Uniform mean over the starting vertices of the cluster. -/
noncomputable def squareClusterMeanExit (S : Finset (ℤ × ℤ)) : ℝ :=
  (∑ p ∈ S, squareClusterExpectedExit S p) / S.card

/-- Nearest-neighbour steps with both endpoints in the cluster. -/
def squareClusterAdjacent (S : Finset (ℤ × ℤ)) (p q : ℤ × ℤ) : Prop :=
  p ∈ S ∧ q ∈ S ∧ ∃ d : Fin 4, q = p + squareClusterStep d

/-- Any two cluster vertices can be joined by steps inside the cluster. -/
def squareClusterConnected (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, Relation.ReflTransGen (squareClusterAdjacent S) p q

/-- The `m` by `m` square with coordinates from `0` to `m - 1`. -/
def squareClusterSquare (m : ℕ) : Finset (ℤ × ℤ) :=
  ((range m) ×ˢ (range m)).image (fun p => ((p.1 : ℤ), (p.2 : ℤ)))

/-- Squares maximize mean first exit time among connected clusters of the same size. -/
def wishpool_target_prop : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ S : Finset (ℤ × ℤ),
    S.card = m ^ 2 → squareClusterConnected S → squareClusterMeanExit S ≤ squareClusterMeanExit (squareClusterSquare m)
