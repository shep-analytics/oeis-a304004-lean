import Mathlib
/-! OEIS A304004 (R. H. Hardin, May 04 2018), offset 1: number of n X 2 0..1 arrays with every
element unequal to 0, 2, 3 or 5 king-move adjacent elements, with upper left element zero.
Data 1,4,7,13,26,49,99,194,… (a(1) = 1, a(2) = 4).

Marked empirical in the entry (formula section, no g.f. is given in this entry):
  Hardin: a(n) = a(n-1) + 3a(n-2) - 4a(n-4) for n>5 (so n ≥ 6; it fails at n = 5:
  a(4) + 3a(3) - 4a(1) = 13 + 21 - 4 = 30 ≠ 26 = a(5), so the printed range is
  correct; a(6) = 49 = 26 + 39 - 16 is the first term it gives).
"Element unequal to k adjacent elements" = exactly k of its king-move neighbors (Chebyshev
distance 1 inside the array, 3 to 5 of them) have a DIFFERENT value than the element itself
(counting neighbors that differ, not neighbors that are equal; a corner cell has 3 neighbors, any
other cell has 5). A brute-force row DP of this reading reproduces the OEIS data, and the
recurrence holds for n = 6..59 and fails only at n = 5 (Math Proofs,
research/scan-20261207/hardin.py). The recurrence has a negative coefficient, so it is stated in ℤ
(n - 1 ... n - 4 are safe since n ≥ 6).
Framing: proves Hardin's empirical recurrence; no published proof found; routine
transfer-matrix result, not novel mathematics. -/
namespace OEIS304004

/-- Cells p, q of the n × 2 array are king-move neighbors: distinct, with row and column
indices each differing by at most 1 (Chebyshev distance 1). -/
def kingAdj {n : ℕ} (p q : Fin n × Fin 2) : Bool :=
  decide (p ≠ q ∧ (p.1 : ℕ) ≤ q.1 + 1 ∧ (q.1 : ℕ) ≤ p.1 + 1 ∧ (p.2 : ℕ) ≤ q.2 + 1 ∧ (q.2 : ℕ) ≤ p.2 + 1)

/-- Number of king-move neighbors of cell p whose value differs from the value at p. -/
def diffNbrs {n : ℕ} (A : Fin n × Fin 2 → Bool) (p : Fin n × Fin 2) : ℕ :=
  (Finset.univ.filter (fun q => kingAdj p q = true ∧ A q ≠ A p)).card

/-- Every element is unequal to 0, 2, 3 or 5 of its king-move adjacent elements. -/
def Valid {n : ℕ} (A : Fin n × Fin 2 → Bool) : Bool :=
  decide (∀ p, diffNbrs A p = 0 ∨ diffNbrs A p = 2 ∨ diffNbrs A p = 3 ∨ diffNbrs A p = 5)

/-- A304004(n): number of n × 2 0..1 arrays (false = 0, true = 1) with every element unequal to
0, 2, 3 or 5 king-move adjacent elements, with upper left element zero (offset 1). -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun A : Fin n × Fin 2 → Bool =>
    (∀ h : 0 < n, A (⟨0, h⟩, 0) = false) ∧ Valid A = true)).card

theorem main :
    ∀ n : ℕ, 6 ≤ n →
      (a n : ℤ) = a (n - 1) + 3 * a (n - 2) - 4 * a (n - 4) := by
  sorry

#eval (List.range 8).map (fun m => a (m + 1))
end OEIS304004
