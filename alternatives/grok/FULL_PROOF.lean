import Mathlib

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
end OEIS304004

namespace HardinNx2   -- reusable n X 2 framework, generic in the local rule `ok`
abbrev Row := Bool × Bool          -- (column 0, column 1)

/-- W ok n p c = number of ways to put n more rows below a row c whose row above is p
(none = c is the top row), all rows from c down being locally valid. -/
def W (ok : Option Row → Row → Option Row → Bool) : ℕ → Option Row → Row → ℕ
  | 0, p, c => if ok p c none then 1 else 0
  | n + 1, p, c =>
      (if ok p c (some (false, false)) then W ok n (some c) (false, false) else 0) +
      (if ok p c (some (false, true)) then W ok n (some c) (false, true) else 0) +
      (if ok p c (some (true, false)) then W ok n (some c) (true, false) else 0) +
      (if ok p c (some (true, true)) then W ok n (some c) (true, true) else 0)

def rowAt {n : ℕ} (A : Fin n × Fin 2 → Bool) (i : ℕ) : Option Row :=
  if h : i < n then some (A (⟨i, h⟩, 0), A (⟨i, h⟩, 1)) else none

/-- Every row i satisfies `ok (row above) (row i) (row below)`; `top` is the row above row 0. -/
def locValid (ok : Option Row → Row → Option Row → Bool) (top : Option Row) {n : ℕ}
    (A : Fin n × Fin 2 → Bool) : Bool :=
  decide (∀ i : Fin n, ok (if (i : ℕ) = 0 then top else rowAt A ((i : ℕ) - 1))
    (A (i, 0), A (i, 1)) (rowAt A ((i : ℕ) + 1)) = true)

def rsum (f : Bool → ℕ) : Option Row → ℕ
  | none => 0
  | some (u, v) => f u + f v

/-- Local rule built from a neighbor weight g (cell value, neighbor value) and a per-cell test. -/
def okOf (g : Bool → Bool → ℕ) (rule : Bool → ℕ → Bool) (p : Option Row) (c : Row) (nx : Option Row) : Bool :=
  rule c.1 (rsum (g c.1) p + g c.1 c.2 + rsum (g c.1) nx) &&
  rule c.2 (rsum (g c.2) p + g c.2 c.1 + rsum (g c.2) nx)

/-- Rule "cell value x with k equal neighbours is allowed iff S x k". -/
def okSame (S : Bool → ℕ → Bool) : Option Row → Row → Option Row → Bool :=
  okOf (fun x y => if y = x then 1 else 0) S

/-- Rule "cell value x with k UNEQUAL neighbours is allowed iff S x k". -/
def okDiff (S : Bool → ℕ → Bool) : Option Row → Row → Option Row → Bool :=
  okOf (fun x y => if y ≠ x then 1 else 0) S

/-- Rule "cell value x with k one-neighbours is allowed iff S x k". -/
def okOne (S : Bool → ℕ → Bool) : Option Row → Row → Option Row → Bool :=
  okOf (fun _ y => if y = true then 1 else 0) S
end HardinNx2

namespace OEIS304004
open HardinNx2

/-- the cell rule: 0, 2, 3 or 5 unequal king-move neighbours (base depth of the statewise identity: d = 1) -/
abbrev ok0235 : Option Row → Row → Option Row → Bool :=
  okDiff (fun _ k => decide (k = 0 ∨ k = 2 ∨ k = 3 ∨ k = 5))

/-- In an n × 2 array the column condition of `kingAdj` is automatic. -/
lemma kingAdj_iff {n : ℕ} (i i' : Fin n) (j j' : Fin 2) :
    kingAdj (i, j) (i', j') = true ↔
      (i, j) ≠ (i', j') ∧ (i : ℕ) ≤ i' + 1 ∧ (i' : ℕ) ≤ i + 1 := by
  unfold kingAdj
  rw [decide_eq_true_iff]
  have hj := j.isLt
  have hj' := j'.isLt
  constructor
  · rintro ⟨h1, h2, h3, -, -⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, h3, ?_, ?_⟩
    · show (j : ℕ) ≤ j' + 1
      omega
    · show (j' : ℕ) ≤ j + 1
      omega

lemma kingAdj_row_ne {n : ℕ} (i i' : Fin n) (j j' : Fin 2) (hne : (i : ℕ) ≠ i')
    (h1 : (i : ℕ) ≤ i' + 1) (h2 : (i' : ℕ) ≤ i + 1) : kingAdj (i, j) (i', j') = true := by
  rw [kingAdj_iff]
  refine ⟨?_, h1, h2⟩
  intro h
  exact hne (congrArg (fun p : Fin n × Fin 2 => (p.1 : ℕ)) h)

lemma kingAdj_far {n : ℕ} (i i' : Fin n) (j j' : Fin 2)
    (h : (i : ℕ) + 1 < i' ∨ (i' : ℕ) + 1 < i) : kingAdj (i, j) (i', j') = false := by
  rw [← Bool.not_eq_true, kingAdj_iff]
  rintro ⟨-, h1, h2⟩
  omega

/-- A sum over rows supported on the rows i-1, i, i+1 collapses to at most three terms. -/
lemma sum_three {n : ℕ} (i : Fin n) (t : Fin n → ℕ)
    (h : ∀ k : Fin n, (i : ℕ) + 1 < k ∨ (k : ℕ) + 1 < i → t k = 0) :
    ∑ k, t k = (if h : (i : ℕ) = 0 then 0 else t ⟨i - 1, by omega⟩) + t i
      + (if h : (i : ℕ) + 1 < n then t ⟨i + 1, h⟩ else 0) := by
  have e : ∀ k : Fin n, t k = (if (k : ℕ) + 1 = i then t k else 0) + (if k = i then t k else 0)
      + (if (k : ℕ) = i + 1 then t k else 0) := by
    intro k
    have hk : (k : ℕ) + 1 = i ∨ (k : ℕ) = i ∨ (k : ℕ) = i + 1 ∨
        ((i : ℕ) + 1 < k ∨ (k : ℕ) + 1 < i) := by omega
    rcases hk with h1 | h1 | h1 | h1
    · have h2 : k ≠ i := fun h => by subst h; omega
      have h3 : ¬ (k : ℕ) = i + 1 := by omega
      rw [if_pos h1, if_neg h2, if_neg h3]; simp
    · have h2 : k = i := Fin.ext h1
      have h3 : ¬ (k : ℕ) = i + 1 := by omega
      have h4 : ¬ (k : ℕ) + 1 = i := by omega
      rw [if_pos h2, if_neg h3, if_neg h4]; simp
    · have h2 : k ≠ i := fun h => by subst h; omega
      have h4 : ¬ (k : ℕ) + 1 = i := by omega
      rw [if_pos h1, if_neg h2, if_neg h4]; simp
    · rw [h k h1]; simp
  rw [Finset.sum_congr rfl (fun k _ => e k), Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · by_cases h0 : (i : ℕ) = 0
      · rw [dif_pos h0]
        apply Finset.sum_eq_zero
        intro k _
        rw [if_neg (by omega)]
      · rw [dif_neg h0, Finset.sum_eq_single (⟨i - 1, by omega⟩ : Fin n)]
        · rw [if_pos (by show (i : ℕ) - 1 + 1 = i; omega)]
        · intro k _ hk
          rw [if_neg]
          intro hk'
          apply hk
          apply Fin.ext
          show (k : ℕ) = i - 1
          omega
        · intro hh; exact absurd (Finset.mem_univ _) hh
    · rw [Finset.sum_ite_eq' Finset.univ i t, if_pos (Finset.mem_univ _)]
  · by_cases h0 : (i : ℕ) + 1 < n
    · rw [dif_pos h0, Finset.sum_eq_single (⟨i + 1, h0⟩ : Fin n)]
      · rw [if_pos rfl]
      · intro k _ hk
        rw [if_neg]
        intro hk'
        exact hk (Fin.ext hk')
      · intro hh; exact absurd (Finset.mem_univ _) hh
    · rw [dif_neg h0]
      apply Finset.sum_eq_zero
      intro k _
      rw [if_neg (by have := k.isLt; omega)]

/-- Same-row contribution: only the other cell of the row is a neighbor. -/
lemma row_self {n : ℕ} (A : Fin n × Fin 2 → Bool) (f : Bool → ℕ) (i : Fin n) : ∀ j : Fin 2,
    (if kingAdj (i, j) (i, 0) = true then f (A (i, 0)) else 0)
      + (if kingAdj (i, j) (i, 1) = true then f (A (i, 1)) else 0) = f (A (i, 1 - j)) := by
  have s0 : kingAdj (i, (0 : Fin 2)) (i, 0) = false := by simp [kingAdj]
  have s1 : kingAdj (i, (1 : Fin 2)) (i, 1) = false := by simp [kingAdj]
  have d01 : kingAdj (i, (0 : Fin 2)) (i, 1) = true := by simp [kingAdj]
  have d10 : kingAdj (i, (1 : Fin 2)) (i, 0) = true := by simp [kingAdj]
  rw [Fin.forall_fin_two]
  constructor
  · rw [s0, d01]; simp
  · rw [s1, d10]; simp

/-- generic in the weight f, so siblings counting unequal neighbors or 1-neighbors reuse it -/
theorem sum_kingAdj {n : ℕ} (A : Fin n × Fin 2 → Bool) (f : Bool → ℕ) (i : Fin n) (j : Fin 2) :
    ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin 2 => kingAdj (i, j) q = true), f (A q)
      = rsum f (if (i : ℕ) = 0 then none else rowAt A ((i : ℕ) - 1)) + f (A (i, 1 - j))
        + rsum f (rowAt A ((i : ℕ) + 1)) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  rw [sum_three i]
  · congr 1
    · congr 1
      · by_cases h0 : (i : ℕ) = 0
        · rw [dif_pos h0, if_pos h0]; rfl
        · have hlt : (i : ℕ) - 1 < n := by omega
          rw [dif_neg h0, if_neg h0,
            kingAdj_row_ne i ⟨i - 1, hlt⟩ j 0 (by show (i : ℕ) ≠ i - 1; omega)
              (by show (i : ℕ) ≤ i - 1 + 1; omega) (by show (i : ℕ) - 1 ≤ i + 1; omega),
            kingAdj_row_ne i ⟨i - 1, hlt⟩ j 1 (by show (i : ℕ) ≠ i - 1; omega)
              (by show (i : ℕ) ≤ i - 1 + 1; omega) (by show (i : ℕ) - 1 ≤ i + 1; omega)]
          simp [rowAt, hlt, rsum]
      · exact row_self A f i j
    · by_cases h0 : (i : ℕ) + 1 < n
      · rw [dif_pos h0,
          kingAdj_row_ne i ⟨i + 1, h0⟩ j 0 (by show (i : ℕ) ≠ i + 1; omega)
            (by show (i : ℕ) ≤ i + 1 + 1; omega) (by show (i : ℕ) + 1 ≤ i + 1; omega),
          kingAdj_row_ne i ⟨i + 1, h0⟩ j 1 (by show (i : ℕ) ≠ i + 1; omega)
            (by show (i : ℕ) ≤ i + 1 + 1; omega) (by show (i : ℕ) + 1 ≤ i + 1; omega)]
        simp [rowAt, h0, rsum]
      · rw [dif_neg h0]
        simp [rowAt, h0, rsum]
  · intro k hk
    rw [kingAdj_far i k j 0 hk, kingAdj_far i k j 1 hk]
    simp

theorem diffNbrs_eq {n : ℕ} (A : Fin n × Fin 2 → Bool) (i : Fin n) (j : Fin 2) :
    diffNbrs A (i, j)
      = rsum (fun y => if y ≠ A (i, j) then 1 else 0) (if (i : ℕ) = 0 then none else rowAt A ((i : ℕ) - 1))
        + (if A (i, 1 - j) ≠ A (i, j) then 1 else 0)
        + rsum (fun y => if y ≠ A (i, j) then 1 else 0) (rowAt A ((i : ℕ) + 1)) := by
  rw [← sum_kingAdj A (fun y => if y ≠ A (i, j) then 1 else 0) i j]
  unfold diffNbrs
  rw [← Finset.filter_filter, Finset.card_filter]

/-- Row-local form of the cell rule at row i. -/
lemma ok0235_row {n : ℕ} (A : Fin n × Fin 2 → Bool) (i : Fin n) :
    ok0235 (if (i : ℕ) = 0 then none else rowAt A ((i : ℕ) - 1)) (A (i, 0), A (i, 1))
        (rowAt A ((i : ℕ) + 1)) = true ↔
      (diffNbrs A (i, 0) = 0 ∨ diffNbrs A (i, 0) = 2 ∨ diffNbrs A (i, 0) = 3 ∨ diffNbrs A (i, 0) = 5) ∧
      (diffNbrs A (i, 1) = 0 ∨ diffNbrs A (i, 1) = 2 ∨ diffNbrs A (i, 1) = 3 ∨ diffNbrs A (i, 1) = 5) := by
  rw [diffNbrs_eq, diffNbrs_eq]
  simp only [ok0235, okDiff, okOf, Bool.and_eq_true, decide_eq_true_iff]
  exact Iff.rfl

theorem valid_eq_locValid {n : ℕ} (A : Fin n × Fin 2 → Bool) : Valid A = locValid ok0235 none A := by
  unfold Valid locValid
  rw [decide_eq_decide]
  constructor
  · intro h i
    exact (ok0235_row A i).2 ⟨h (i, 0), h (i, 1)⟩
  · rintro h ⟨i, j⟩
    have := (ok0235_row A i).1 (h i)
    revert j
    rw [Fin.forall_fin_two]
    exact this

theorem a_succ_filter (n : ℕ) : a (n + 1) = (Finset.univ.filter (fun A : Fin (n + 1) × Fin 2 → Bool =>
    A (0, 0) = false ∧ locValid ok0235 none A = true)).card := by
  unfold a
  refine congrArg Finset.card (Finset.filter_congr fun A _ => ?_)
  rw [valid_eq_locValid]
  constructor
  · rintro ⟨h, v⟩
    exact ⟨h (Nat.succ_pos n), v⟩
  · rintro ⟨h, v⟩
    exact ⟨fun _ => h, v⟩

end OEIS304004

namespace HardinNx2

/-- One transfer step, as a linear functional of the depth-n table. -/
def step (ok : Option Row → Row → Option Row → Bool) (p : Option Row) (c : Row)
    (F : Option Row → Row → ℕ) : ℕ :=
  (if ok p c (some (false, false)) then F (some c) (false, false) else 0) +
  (if ok p c (some (false, true)) then F (some c) (false, true) else 0) +
  (if ok p c (some (true, false)) then F (some c) (true, false) else 0) +
  (if ok p c (some (true, true)) then F (some c) (true, true) else 0)

lemma W_step (ok : Option Row → Row → Option Row → Bool) (n : ℕ) (p : Option Row) (c : Row) :
    W ok (n + 1) p c = step ok p c (W ok n) := rfl

lemma step_lin5 (ok : Option Row → Row → Option Row → Bool) (p : Option Row) (c : Row)
    (c1 c2 c3 c4 c5 : ℕ) (F1 F2 F3 F4 F5 : Option Row → Row → ℕ) :
    step ok p c (fun q d => c1 * F1 q d + c2 * F2 q d + c3 * F3 q d + c4 * F4 q d + c5 * F5 q d)
      = c1 * step ok p c F1 + c2 * step ok p c F2 + c3 * step ok p c F3 + c4 * step ok p c F4
        + c5 * step ok p c F5 := by
  unfold step
  split_ifs <;> ring

/-- Generic propagation (order ≤ 5, natural coefficients for lags 1..5): a statewise linear relation
between the depth tables 5, 4, 3, 2, 1, 0 (a finite check, 20 states) holds at every depth.
An order-k recurrence with base depth d and k + d = 5 is the special case of trailing zero coefficients. -/
theorem W_rec5 (ok : Option Row → Row → Option Row → Bool) (c1 c2 c3 c4 c5 : ℕ)
    (h : ∀ p c, W ok 5 p c = c1 * W ok 4 p c + c2 * W ok 3 p c + c3 * W ok 2 p c + c4 * W ok 1 p c
      + c5 * W ok 0 p c) :
    ∀ n p c, W ok (n + 5) p c = c1 * W ok (n + 4) p c + c2 * W ok (n + 3) p c + c3 * W ok (n + 2) p c
      + c4 * W ok (n + 1) p c + c5 * W ok n p c := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    intro p c
    have e : W ok (n + 5) = fun q d => c1 * W ok (n + 4) q d + c2 * W ok (n + 3) q d
        + c3 * W ok (n + 2) q d + c4 * W ok (n + 1) q d + c5 * W ok n q d := by
      funext q d; exact ih q d
    show W ok ((n + 5) + 1) p c = c1 * W ok ((n + 4) + 1) p c + c2 * W ok ((n + 3) + 1) p c
      + c3 * W ok ((n + 2) + 1) p c + c4 * W ok ((n + 1) + 1) p c + c5 * W ok (n + 1) p c
    rw [W_step ok (n + 5), W_step ok (n + 4), W_step ok (n + 3), W_step ok (n + 2), W_step ok (n + 1),
      W_step ok n, e, step_lin5]

lemma step_lin6 (ok : Option Row → Row → Option Row → Bool) (p : Option Row) (c : Row)
    (c0 c1 c2 c3 c4 c5 : ℕ) (F0 F1 F2 F3 F4 F5 : Option Row → Row → ℕ) :
    step ok p c (fun q d => c0 * F0 q d + c1 * F1 q d + c2 * F2 q d + c3 * F3 q d + c4 * F4 q d + c5 * F5 q d)
      = c0 * step ok p c F0 + c1 * step ok p c F1 + c2 * step ok p c F2 + c3 * step ok p c F3
        + c4 * step ok p c F4 + c5 * step ok p c F5 := by
  unfold step
  split_ifs <;> ring

/-- Two-sided propagation: a statewise relation between depths 0..5 with natural coefficients on both
sides holds at every depth. -/
theorem W_bal5 (ok : Option Row → Row → Option Row → Bool) (l0 l1 l2 l3 l4 l5 r0 r1 r2 r3 r4 r5 : ℕ)
    (h : ∀ p c, l0 * W ok 0 p c + l1 * W ok 1 p c + l2 * W ok 2 p c + l3 * W ok 3 p c + l4 * W ok 4 p c
          + l5 * W ok 5 p c
        = r0 * W ok 0 p c + r1 * W ok 1 p c + r2 * W ok 2 p c + r3 * W ok 3 p c + r4 * W ok 4 p c
          + r5 * W ok 5 p c) :
    ∀ n p c, l0 * W ok n p c + l1 * W ok (n + 1) p c + l2 * W ok (n + 2) p c + l3 * W ok (n + 3) p c
          + l4 * W ok (n + 4) p c + l5 * W ok (n + 5) p c
        = r0 * W ok n p c + r1 * W ok (n + 1) p c + r2 * W ok (n + 2) p c + r3 * W ok (n + 3) p c
          + r4 * W ok (n + 4) p c + r5 * W ok (n + 5) p c := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    intro p c
    have e : (fun q d => l0 * W ok n q d + l1 * W ok (n + 1) q d + l2 * W ok (n + 2) q d
          + l3 * W ok (n + 3) q d + l4 * W ok (n + 4) q d + l5 * W ok (n + 5) q d)
        = (fun q d => r0 * W ok n q d + r1 * W ok (n + 1) q d + r2 * W ok (n + 2) q d
          + r3 * W ok (n + 3) q d + r4 * W ok (n + 4) q d + r5 * W ok (n + 5) q d) :=
      funext fun q => funext fun d => ih q d
    have s := congrArg (step ok p c) e
    rw [step_lin6, step_lin6] at s
    exact s

theorem W_succ (ok : Option Row → Row → Option Row → Bool) (n : ℕ) (p : Option Row) (c : Row) :
    W ok (n + 1) p c = ∑ d : Row, if ok p c (some d) = true then W ok n (some c) d else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, W]
  ring

def tail {n : ℕ} (A : Fin (n + 1) × Fin 2 → Bool) : Fin n × Fin 2 → Bool :=
  fun q => A (q.1.succ, q.2)

def cons {n : ℕ} (c : Row) (B : Fin n × Fin 2 → Bool) : Fin (n + 1) × Fin 2 → Bool :=
  fun q => Fin.cases (if q.2 = 0 then c.1 else c.2) (fun i => B (i, q.2)) q.1

lemma tail_cons {n : ℕ} (c : Row) (B : Fin n × Fin 2 → Bool) : tail (cons c B) = B := rfl

lemma cons_row0 {n : ℕ} (c : Row) (B : Fin n × Fin 2 → Bool) :
    (cons c B (0, 0), cons c B (0, 1)) = c := by
  simp [cons]

lemma cons_tail {n : ℕ} (A : Fin (n + 1) × Fin 2 → Bool) :
    cons (A (0, 0), A (0, 1)) (tail A) = A := by
  funext ⟨i, j⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · revert j
    rw [Fin.forall_fin_two]
    constructor <;> simp [cons]
  · rfl

lemma rowAt_zero {n : ℕ} (A : Fin (n + 1) × Fin 2 → Bool) :
    rowAt A 0 = some (A (0, 0), A (0, 1)) := by
  simp [rowAt]

lemma rowAt_tail {n : ℕ} (A : Fin (n + 1) × Fin 2 → Bool) (i : ℕ) :
    rowAt A (i + 1) = rowAt (tail A) i := by
  by_cases h : i < n
  · simp [rowAt, h, tail, Fin.succ]
  · simp [rowAt, h]

lemma locValid_tail {n : ℕ} (ok : Option Row → Row → Option Row → Bool)
    (top : Option Row) (A : Fin (n + 1) × Fin 2 → Bool) :
    locValid ok top A = true ↔
      ok top (A (0, 0), A (0, 1)) (rowAt (tail A) 0) = true ∧
      locValid ok (some (A (0, 0), A (0, 1))) (tail A) = true := by
  unfold locValid
  rw [decide_eq_true_iff, decide_eq_true_iff, Fin.forall_fin_succ]
  refine and_congr ?_ (forall_congr' fun i => ?_)
  · have e : rowAt A (((0 : Fin (n + 1)) : ℕ) + 1) = rowAt (tail A) 0 := rowAt_tail A 0
    rw [e]
    rfl
  · have e1 : rowAt A ((i.succ : ℕ) + 1) = rowAt (tail A) ((i : ℕ) + 1) := rowAt_tail A _
    have e2 : (if (i.succ : ℕ) = 0 then top else rowAt A ((i.succ : ℕ) - 1))
        = (if (i : ℕ) = 0 then some (A (0, 0), A (0, 1)) else rowAt (tail A) ((i : ℕ) - 1)) := by
      have hs : ¬ ((i.succ : ℕ) = 0) := by simp
      rw [if_neg hs]
      show rowAt A (i : ℕ) = _
      by_cases h0 : (i : ℕ) = 0
      · rw [if_pos h0, h0, rowAt_zero]
      · rw [if_neg h0]
        have : (i : ℕ) = ((i : ℕ) - 1) + 1 := by omega
        rw [this, rowAt_tail]
        simp
    rw [e1, e2]
    rfl

lemma card_split (ok : Option Row → Row → Option Row → Bool) (n : ℕ) (top : Option Row) (c : Row) :
    (Finset.univ.filter (fun A : Fin (n + 1) × Fin 2 → Bool =>
      (A (0, 0), A (0, 1)) = c ∧ locValid ok top A = true)).card =
    (Finset.univ.filter (fun B : Fin n × Fin 2 → Bool =>
      ok top c (rowAt B 0) = true ∧ locValid ok (some c) B = true)).card := by
  apply Finset.card_nbij' (i := tail) (j := cons c)
  · intro A hA
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hA ⊢
    obtain ⟨h1, h2⟩ := hA
    rw [locValid_tail, h1] at h2
    exact h2
  · intro B hB
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hB ⊢
    refine ⟨cons_row0 c B, ?_⟩
    rw [locValid_tail, cons_row0, tail_cons]
    exact hB
  · intro A hA
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hA
    rw [← hA.1]
    exact cons_tail A
  · intro B _
    exact tail_cons c B

lemma card_fiber (ok : Option Row → Row → Option Row → Bool) (n : ℕ) (top : Option Row) (c : Row) :
    (Finset.univ.filter (fun B : Fin (n + 1) × Fin 2 → Bool =>
      ok top c (rowAt B 0) = true ∧ locValid ok (some c) B = true)).card =
    ∑ d : Row, if ok top c (some d) = true then
      (Finset.univ.filter (fun B : Fin (n + 1) × Fin 2 → Bool =>
        (B (0, 0), B (0, 1)) = d ∧ locValid ok (some c) B = true)).card else 0 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun B : Fin (n + 1) × Fin 2 → Bool => (B (0, 0), B (0, 1)))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.filter_filter]
  by_cases h : ok top c (some d) = true
  · rw [if_pos h]
    congr 1
    ext B
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowAt_zero]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩
      exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩
      exact ⟨⟨by rw [h3]; exact h, h2⟩, h3⟩
  · rw [if_neg h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro B - ⟨⟨h1, _⟩, h3⟩
    rw [rowAt_zero, h3] at h1
    exact h h1

theorem card_firstRow (ok : Option Row → Row → Option Row → Bool) :
    ∀ (n : ℕ) (top : Option Row) (c : Row),
    (Finset.univ.filter (fun A : Fin (n + 1) × Fin 2 → Bool =>
      (A (0, 0), A (0, 1)) = c ∧ locValid ok top A = true)).card = W ok n top c := by
  intro n
  induction n with
  | zero =>
    intro top c
    rw [card_split]
    have hr : ∀ B : Fin 0 × Fin 2 → Bool, rowAt B 0 = none := fun B => by simp [rowAt]
    have hl : ∀ B : Fin 0 × Fin 2 → Bool, locValid ok (some c) B = true := fun B => by
      simp [locValid]
    simp only [hr, hl, and_true]
    by_cases h : ok top c none = true
    · simp [W, h]
    · simp [W, h]
  | succ n ih =>
    intro top c
    rw [card_split, card_fiber, W_succ]
    simp only [ih]

theorem card_topLeft (ok : Option Row → Row → Option Row → Bool) (n : ℕ) :
    (Finset.univ.filter (fun A : Fin (n + 1) × Fin 2 → Bool =>
      A (0, 0) = false ∧ locValid ok none A = true)).card
      = W ok n none (false, false) + W ok n none (false, true) := by
  rw [← card_firstRow, ← card_firstRow, ← Finset.card_union_of_disjoint]
  · congr 1
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Prod.mk.injEq]
    cases h : A (0, 1) <;> simp
  · rw [Finset.disjoint_filter]
    rintro A - ⟨h1, _⟩ ⟨h2, _⟩
    rw [h1] at h2
    exact absurd h2 (by decide)

/-- No top-left normalization: all four top rows count. -/
theorem card_all (ok : Option Row → Row → Option Row → Bool) (n : ℕ) :
    (Finset.univ.filter (fun A : Fin (n + 1) × Fin 2 → Bool => locValid ok none A = true)).card
      = W ok n none (false, false) + W ok n none (false, true) + W ok n none (true, false)
        + W ok n none (true, true) := by
  have key : ∀ d : Row, ((Finset.univ.filter (fun A : Fin (n + 1) × Fin 2 → Bool =>
      locValid ok none A = true)).filter (fun A => (A (0, 0), A (0, 1)) = d)).card = W ok n none d := by
    intro d
    rw [← card_firstRow ok n none d, Finset.filter_filter]
    refine congrArg Finset.card (Finset.filter_congr fun A _ => ?_)
    exact and_comm
  rw [Finset.card_eq_sum_card_fiberwise (f := fun A : Fin (n + 1) × Fin 2 → Bool => (A (0, 0), A (0, 1)))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  simp only [key]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  ring


end HardinNx2

namespace OEIS304004
open HardinNx2

theorem a_bridge (n : ℕ) : a (n + 1) = W ok0235 n none (false, false) + W ok0235 n none (false, true) := by
  rw [a_succ_filter, card_topLeft]


/-- Transfer a certified literal table through one step. -/
lemma W_next (k : ℕ) (F : Option Row → Row → ℕ)
    (h : ∀ p c, W ok0235 k p c = F p c) :
    ∀ p c, W ok0235 (k + 1) p c = step ok0235 p c F := by
  intro p c
  have hF : W ok0235 k = F := funext fun p => funext fun c => h p c
  rw [W_step, hF]

def T0 : Option Row → Row → ℕ
  | none, (false, false) => 1
  | none, (false, true) => 0
  | none, (true, false) => 0
  | none, (true, true) => 1
  | some (false, false), (false, false) => 1
  | some (false, false), (false, true) => 0
  | some (false, false), (true, false) => 0
  | some (false, false), (true, true) => 1
  | some (false, true), (false, false) => 0
  | some (false, true), (false, true) => 1
  | some (false, true), (true, false) => 1
  | some (false, true), (true, true) => 0
  | some (true, false), (false, false) => 0
  | some (true, false), (false, true) => 1
  | some (true, false), (true, false) => 1
  | some (true, false), (true, true) => 0
  | some (true, true), (false, false) => 1
  | some (true, true), (false, true) => 0
  | some (true, true), (true, false) => 0
  | some (true, true), (true, true) => 1

def T1 : Option Row → Row → ℕ
  | none, (false, false) => 2
  | none, (false, true) => 2
  | none, (true, false) => 2
  | none, (true, true) => 2
  | some (false, false), (false, false) => 2
  | some (false, false), (false, true) => 0
  | some (false, false), (true, false) => 0
  | some (false, false), (true, true) => 1
  | some (false, true), (false, false) => 1
  | some (false, true), (false, true) => 2
  | some (false, true), (true, false) => 2
  | some (false, true), (true, true) => 1
  | some (true, false), (false, false) => 1
  | some (true, false), (false, true) => 2
  | some (true, false), (true, false) => 2
  | some (true, false), (true, true) => 1
  | some (true, true), (false, false) => 1
  | some (true, true), (false, true) => 0
  | some (true, true), (true, false) => 0
  | some (true, true), (true, true) => 2

def T2 : Option Row → Row → ℕ
  | none, (false, false) => 3
  | none, (false, true) => 4
  | none, (true, false) => 4
  | none, (true, true) => 3
  | some (false, false), (false, false) => 3
  | some (false, false), (false, true) => 1
  | some (false, false), (true, false) => 1
  | some (false, false), (true, true) => 2
  | some (false, true), (false, false) => 1
  | some (false, true), (false, true) => 4
  | some (false, true), (true, false) => 4
  | some (false, true), (true, true) => 1
  | some (true, false), (false, false) => 1
  | some (true, false), (false, true) => 4
  | some (true, false), (true, false) => 4
  | some (true, false), (true, true) => 1
  | some (true, true), (false, false) => 2
  | some (true, true), (false, true) => 1
  | some (true, true), (true, false) => 1
  | some (true, true), (true, true) => 3

def T3 : Option Row → Row → ℕ
  | none, (false, false) => 5
  | none, (false, true) => 8
  | none, (true, false) => 8
  | none, (true, true) => 5
  | some (false, false), (false, false) => 5
  | some (false, false), (false, true) => 1
  | some (false, false), (true, false) => 1
  | some (false, false), (true, true) => 5
  | some (false, true), (false, false) => 4
  | some (false, true), (false, true) => 8
  | some (false, true), (true, false) => 8
  | some (false, true), (true, true) => 4
  | some (true, false), (false, false) => 4
  | some (true, false), (false, true) => 8
  | some (true, false), (true, false) => 8
  | some (true, false), (true, true) => 4
  | some (true, true), (false, false) => 5
  | some (true, true), (false, true) => 1
  | some (true, true), (true, false) => 1
  | some (true, true), (true, true) => 5

def T4 : Option Row → Row → ℕ
  | none, (false, false) => 10
  | none, (false, true) => 16
  | none, (true, false) => 16
  | none, (true, true) => 10
  | some (false, false), (false, false) => 10
  | some (false, false), (false, true) => 4
  | some (false, false), (true, false) => 4
  | some (false, false), (true, true) => 7
  | some (false, true), (false, false) => 7
  | some (false, true), (false, true) => 16
  | some (false, true), (true, false) => 16
  | some (false, true), (true, true) => 7
  | some (true, false), (false, false) => 7
  | some (true, false), (false, true) => 16
  | some (true, false), (true, false) => 16
  | some (true, false), (true, true) => 7
  | some (true, true), (false, false) => 7
  | some (true, true), (false, true) => 4
  | some (true, true), (true, false) => 4
  | some (true, true), (true, true) => 10

def T5 : Option Row → Row → ℕ
  | none, (false, false) => 17
  | none, (false, true) => 32
  | none, (true, false) => 32
  | none, (true, true) => 17
  | some (false, false), (false, false) => 17
  | some (false, false), (false, true) => 7
  | some (false, false), (true, false) => 7
  | some (false, false), (true, true) => 18
  | some (false, true), (false, false) => 15
  | some (false, true), (false, true) => 32
  | some (false, true), (true, false) => 32
  | some (false, true), (true, true) => 15
  | some (true, false), (false, false) => 15
  | some (true, false), (false, true) => 32
  | some (true, false), (true, false) => 32
  | some (true, false), (true, true) => 15
  | some (true, true), (false, false) => 18
  | some (true, true), (false, true) => 7
  | some (true, true), (true, false) => 7
  | some (true, true), (true, true) => 17

theorem W0_tbl : ∀ p c, W ok0235 0 p c = T0 p c := by
  decide +kernel

theorem T1_step : ∀ p c, step ok0235 p c T0 = T1 p c := by
  decide +kernel

theorem W1_tbl : ∀ p c, W ok0235 1 p c = T1 p c :=
  fun p c => (W_next 0 T0 W0_tbl p c).trans (T1_step p c)

theorem T2_step : ∀ p c, step ok0235 p c T1 = T2 p c := by
  decide +kernel

theorem W2_tbl : ∀ p c, W ok0235 2 p c = T2 p c :=
  fun p c => (W_next 1 T1 W1_tbl p c).trans (T2_step p c)

theorem T3_step : ∀ p c, step ok0235 p c T2 = T3 p c := by
  decide +kernel

theorem W3_tbl : ∀ p c, W ok0235 3 p c = T3 p c :=
  fun p c => (W_next 2 T2 W2_tbl p c).trans (T3_step p c)

theorem T4_step : ∀ p c, step ok0235 p c T3 = T4 p c := by
  decide +kernel

theorem W4_tbl : ∀ p c, W ok0235 4 p c = T4 p c :=
  fun p c => (W_next 3 T3 W3_tbl p c).trans (T4_step p c)

theorem T5_step : ∀ p c, step ok0235 p c T4 = T5 p c := by
  decide +kernel

theorem W5_tbl : ∀ p c, W ok0235 5 p c = T5 p c :=
  fun p c => (W_next 4 T4 W4_tbl p c).trans (T5_step p c)

theorem tbl_rel : ∀ p c, 0 * T0 p c + 4 * T1 p c + 0 * T2 p c + 0 * T3 p c + 0 * T4 p c + 1 * T5 p c
    = 0 * T0 p c + 0 * T1 p c + 0 * T2 p c + 3 * T3 p c + 1 * T4 p c + 0 * T5 p c := by
  decide +kernel

/-- Statewise identity W5 + 4 W1 = W4 + 3 W3 (base depth one). -/
theorem W_base : ∀ p c, 0 * W ok0235 0 p c + 4 * W ok0235 1 p c + 0 * W ok0235 2 p c + 0 * W ok0235 3 p c
      + 0 * W ok0235 4 p c + 1 * W ok0235 5 p c
    = 0 * W ok0235 0 p c + 0 * W ok0235 1 p c + 0 * W ok0235 2 p c + 3 * W ok0235 3 p c
      + 1 * W ok0235 4 p c + 0 * W ok0235 5 p c := by
  intro p c
  rw [W5_tbl, W4_tbl, W3_tbl, W2_tbl, W1_tbl, W0_tbl]
  exact tbl_rel p c

theorem a_rec (m : ℕ) : a (m + 6) + 4 * a (m + 2) = a (m + 5) + 3 * a (m + 4) := by
  have h := W_bal5 ok0235 0 4 0 0 0 1 0 0 0 3 1 0 W_base m
  have e1 := h none (false, false)
  have e2 := h none (false, true)
  rw [a_bridge (m + 5), a_bridge (m + 4), a_bridge (m + 3), a_bridge (m + 1)]
  omega

theorem a_vals5 : a 1 = 1 ∧ a 2 = 4 ∧ a 3 = 7 ∧ a 4 = 13 ∧ a 5 = 26 :=
  ⟨(a_bridge 0).trans (by rw [W0_tbl, W0_tbl]; rfl), (a_bridge 1).trans (by rw [W1_tbl, W1_tbl]; rfl),
   (a_bridge 2).trans (by rw [W2_tbl, W2_tbl]; rfl), (a_bridge 3).trans (by rw [W3_tbl, W3_tbl]; rfl),
   (a_bridge 4).trans (by rw [W4_tbl, W4_tbl]; rfl)⟩

/-- Arithmetic for an abstract sequence b (never applied by a tactic to closed terms `a k`). -/
lemma rec_int_of_bal (b : ℕ → ℕ)
    (h : ∀ m, b (m + 6) + 4 * b (m + 2) = b (m + 5) + 3 * b (m + 4)) :
    ∀ n : ℕ, 6 ≤ n → (b n : ℤ) = b (n - 1) + 3 * b (n - 2) - 4 * b (n - 4) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have s1 : m + 6 - 1 = m + 5 := by omega
  have s2 : m + 6 - 2 = m + 4 := by omega
  have s4 : m + 6 - 4 = m + 2 := by omega
  rw [s1, s2, s4]
  have := h m
  omega

theorem full_result :
    ∀ n : ℕ, 6 ≤ n →
      (a n : ℤ) = a (n - 1) + 3 * a (n - 2) - 4 * a (n - 4) :=
  rec_int_of_bal a a_rec

lemma vals678_of_bal (b : ℕ → ℕ) (v2 : b 2 = 4) (v3 : b 3 = 7) (v4 : b 4 = 13) (v5 : b 5 = 26)
    (h : ∀ m, b (m + 6) + 4 * b (m + 2) = b (m + 5) + 3 * b (m + 4)) :
    b 6 = 49 ∧ b 7 = 99 ∧ b 8 = 194 := by
  have h0 : b 6 + 4 * b 2 = b 5 + 3 * b 4 := h 0
  have h1 : b 7 + 4 * b 3 = b 6 + 3 * b 5 := h 1
  have h2 : b 8 + 4 * b 4 = b 7 + 3 * b 6 := h 2
  omega

lemma rec_fails_of_vals (b : ℕ → ℕ) (v1 : b 1 = 1) (v3 : b 3 = 7) (v4 : b 4 = 13) (v5 : b 5 = 26) :
    (b 5 : ℤ) ≠ b 4 + 3 * b 3 - 4 * b 1 := by
  omega

theorem a_vals304004 :
    a 1 = 1 ∧ a 2 = 4 ∧ a 3 = 7 ∧ a 4 = 13 ∧ a 5 = 26 ∧ a 6 = 49 ∧ a 7 = 99 ∧ a 8 = 194 :=
  match a_vals5 with
  | ⟨v1, v2, v3, v4, v5⟩ =>
    match vals678_of_bal a v2 v3 v4 v5 a_rec with
    | ⟨v6, v7, v8⟩ => ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩

/-- The printed range n > 5 is sharp: 26 ≠ 30. -/
theorem rec_fails_at_5 : (a 5 : ℤ) ≠ a 4 + 3 * a 3 - 4 * a 1 :=
  match a_vals5 with
  | ⟨v1, _, v3, v4, v5⟩ => rec_fails_of_vals a v1 v3 v4 v5

/-- The statewise identity does not hold one depth lower (state none, (false, true): 16 + 0 ≠ 8 + 12). -/
theorem base_fails_at_depth0 : ¬ ∀ p c, W ok0235 4 p c + 4 * W ok0235 0 p c
    = W ok0235 3 p c + 3 * W ok0235 2 p c := by
  intro h
  have he := h none (false, true)
  rw [W4_tbl, W3_tbl, W2_tbl, W0_tbl] at he
  exact absurd he (by decide)

end OEIS304004
