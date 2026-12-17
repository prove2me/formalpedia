-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a268622
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:16.602374+00:00
-- url     : https://prove2.me/submissions/18a268cd-8236-4046-a4a5-2f9301d616dc

import Mathlib
import Definitions.hex_8e.hex_19.Def_Sublemma_Rem_oeis_a268622

set_option autoImplicit false

open Problem
open PowerSeries

/-!
Proof of the three conjectures for A268622 (n X 2 arrays over 0..2 with at most one horizontally
or vertically adjacent pair totalling two).

Reading the array row by row, the number of pairs totalling two is the badness of the first row
plus a cost accumulated by the following rows (`pairs_eq`): each new row p below a row q adds
its own badness (`row`) and the number of columns where q and p total two (`vertical`).
`count m q b` counts the sequences of m rows below q of cost at most b, and peeling off the first
row gives a recursion over the nine rows (`count_succ`). By induction:
* below a row that does not total two, `count m q 0 = 3^m`;
* below a row that totals two, `count (m+1) q 0 = 2 * 3^m`;
* below a row that does not total two, `count (m+1) q 1 = (8m+18) 3^m / 3`.
Six rows do not total two and three do, so a(m+2) = 6 count (m+1) _ 1 + 3 count (m+1) _ 0
= 2 * 3^m * (8m+21), which is the closed form; the recurrence and the generating function follow.
-/

namespace CountRows

open Problem (pairsTotallingTwo a)

abbrev Row := Fin 3 × Fin 3
abbrev Grid (m : ℕ) := Fin m → Fin 2 → Fin 3

/-- Whether a row (x, y) totals two (1) or not (0). -/
def row (q : Row) : ℕ := if (q.1 : ℕ) + (q.2 : ℕ) = 2 then 1 else 0

/-- The number of columns where the row q above the row p totals two. -/
def vertical (q p : Row) : ℕ :=
  (if (q.1 : ℕ) + (p.1 : ℕ) = 2 then 1 else 0) + (if (q.2 : ℕ) + (p.2 : ℕ) = 2 then 1 else 0)

/-- The cost of a sequence of rows placed below the row q (q's own row pair not counted). -/
def cost : (m : ℕ) → Row → (Grid m) → ℕ
  | 0, _, _ => 0
  | m + 1, q, g => row (g 0 0, g 0 1) + vertical q (g 0 0, g 0 1) +
      cost m (g 0 0, g 0 1) (Fin.tail g)

theorem pairs_succ (m : ℕ) (x : Grid (m + 2)) :
    pairsTotallingTwo (m + 1) x = row (x 0 0, x 0 1) +
      vertical (x 0 0, x 0 1) (x 1 0, x 1 1) + pairsTotallingTwo m (Fin.tail x) := by
  unfold pairsTotallingTwo row vertical
  simp only [Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_succ, Fin.tail, Fin.castSucc_zero, Fin.succ_zero_eq_one,
    Fin.succ_castSucc, Fin.sum_univ_zero]
  ac_rfl

theorem pairs_eq (m : ℕ) (x : Grid (m + 1)) :
    pairsTotallingTwo m x = row (x 0 0, x 0 1) + cost m (x 0 0, x 0 1) (Fin.tail x) := by
  induction m with
  | zero =>
    unfold pairsTotallingTwo row
    simp only [Finset.card_filter, Finset.univ_eq_empty, Finset.sum_empty, cost]
    rfl
  | succ m ih =>
    rw [pairs_succ, ih]
    simp only [cost, Fin.tail, Fin.succ_zero_eq_one]
    ring

/-- The number of sequences of `m` rows below the row `q` with cost at most `b`. -/
def count (m : ℕ) (q : Row) (b : ℕ) : ℕ :=
  ∑ g : Grid m, if cost m q g ≤ b then 1 else 0

theorem count_zero (q : Row) (b : ℕ) : count 0 q b = 1 := by
  unfold count
  rw [Fintype.sum_unique]
  simp [cost]

theorem count_succ (m : ℕ) (q : Row) (b : ℕ) :
    count (m + 1) q b = ∑ x : Fin 3, ∑ y : Fin 3,
      if row (x, y) + vertical q (x, y) ≤ b then
        count m (x, y) (b - (row (x, y) + vertical q (x, y))) else 0 := by
  unfold count
  rw [Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 2 → Fin 3).symm _
    (fun z => if cost (m + 1) q (Fin.cons z.1 z.2 : Grid (m + 1)) ≤ b
      then 1 else 0) (fun g => by simp), Fintype.sum_prod_type]
  rw [Fintype.sum_equiv (piFinTwoEquiv fun _ => Fin 3) _
    (fun z : Row => if row z + vertical q z ≤ b then
        ∑ g : Grid m, if cost m z g ≤ b - (row z + vertical q z)
          then 1 else 0 else 0) ?_, Fintype.sum_prod_type]
  intro p
  simp only [cost, Fin.cons_zero, Fin.tail_cons, piFinTwoEquiv_apply]
  split_ifs with h
  · refine Finset.sum_congr rfl fun g _ => ?_
    exact if_congr (by omega) rfl rfl
  · refine Finset.sum_eq_zero fun g _ => ?_
    exact if_neg (by omega)

theorem a_succ (m : ℕ) :
    a (m + 1) = ∑ x : Fin 3, ∑ y : Fin 3,
      if row (x, y) ≤ 1 then count m (x, y) (1 - row (x, y)) else 0 := by
  rw [a, Finset.card_filter]
  rw [Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 2 → Fin 3).symm _
    (fun z => if pairsTotallingTwo m (Fin.cons z.1 z.2 : Grid (m + 1)) ≤ 1
      then 1 else 0) (fun g => by simp), Fintype.sum_prod_type]
  rw [Fintype.sum_equiv (piFinTwoEquiv fun _ => Fin 3) _
    (fun z : Row => if row z ≤ 1 then
        ∑ g : Grid m, if cost m z g ≤ 1 - row z
          then 1 else 0 else 0) ?_, Fintype.sum_prod_type]
  · rfl
  intro p
  simp only [pairs_eq, Fin.cons_zero, Fin.tail_cons, piFinTwoEquiv_apply]
  split_ifs with h
  · refine Finset.sum_congr rfl fun g _ => ?_
    exact if_congr (by omega) rfl rfl
  · refine Finset.sum_eq_zero fun g _ => ?_
    exact if_neg (by omega)

theorem zero_good (m : ℕ) : ∀ q : Row, row q = 0 → count m q 0 = 3 ^ m := by
  induction m with
  | zero => intro q _; exact count_zero q 0
  | succ m ih =>
    rintro ⟨x, y⟩ hq
    rw [count_succ]
    fin_cases x <;> fin_cases y <;>
      simp_all [row, vertical, Fin.sum_univ_three] <;> ring

theorem zero_bad (m : ℕ) (q : Row) (hq : row q = 1) :
    count (m + 1) q 0 = 2 * 3 ^ m := by
  obtain ⟨x, y⟩ := q
  rw [count_succ]
  fin_cases x <;> fin_cases y <;>
    simp_all [row, vertical, Fin.sum_univ_three, zero_good] <;> ring

theorem one_good (m : ℕ) : ∀ q : Row, row q = 0 →
    (count (m + 1) q 1 : ℚ) = (8 * m + 18) * 3 ^ m / 3 := by
  induction m with
  | zero =>
    rintro ⟨x, y⟩ h
    have six : ∀ p q : Fin 3, row (p,q) = 0 → (∑ i : Fin 3, ∑ j : Fin 3,
        if row (i,j) + vertical (p,q) (i,j) ≤ 1 then 1 else 0) = 6 := by decide
    rw [count_succ]
    simp only [count_zero]
    rw [six x y h]
    norm_num
  | succ m ih =>
    rintro ⟨x, y⟩ hq
    rw [count_succ]
    fin_cases x <;> fin_cases y <;>
      simp_all [row, vertical, Fin.sum_univ_three, zero_good, zero_bad] <;>
      ring

theorem a_zero : a 0 = 0 := rfl

theorem a_one : a 1 = 9 := by
  rw [a_succ]
  simp only [count_zero]
  decide

theorem closed (k : ℕ) : (a (k + 2) : ℚ) = 2 * 3 ^ k * (8 * k + 21) := by
  rw [a_succ]
  simp [row, Fin.sum_univ_three, one_good, zero_bad]
  ring

theorem recurrence (k : ℕ) :
    (a (k + 4) : ℚ) = 6 * a (k + 3) - 9 * a (k + 2) := by
  rw [closed (k + 2), closed (k + 1), closed k]
  push_cast
  ring

end CountRows

open CountRows Problem PowerSeries in
theorem solution :
    (∀ n : ℕ, 4 ≤ n → (a n : ℤ) = 6 * a (n - 1) - 9 * a (n - 2)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * (1 - 3 * X) ^ 2 =
      3 * X * (3 - X) * (1 - X)) ∧
    (∀ n : ℕ, 2 ≤ n → (a n : ℚ) = 2 * 3 ^ ((n : ℤ) - 2) * (5 + 8 * n)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    exact_mod_cast recurrence k
  · let F := PowerSeries.mk (fun n => (a n : ℚ))
    change F * _ = _
    have key : F * (1 - 3 * X) ^ 2 =
        F * X ^ 0 - C 6 * (F * X ^ 1) + C 9 * (F * X ^ 2) := by
      simp only [map_ofNat]
      ring
    have rhs : (3 * X * (3 - X) * (1 - X) : ℚ⟦X⟧) =
        C 9 * X ^ 1 - C 12 * X ^ 2 + C 3 * X ^ 3 := by
      simp only [map_ofNat]
      ring
    rw [key, rhs]
    ext k
    simp only [map_sub, map_add, coeff_C_mul_X_pow]
    simp only [coeff_C_mul, coeff_mul_X_pow', F, coeff_mk]
    by_cases hk : k < 4
    · interval_cases k <;> norm_num [a_zero, a_one, closed 0, closed 1]
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
      simp (disch := omega) only [if_pos, if_neg, Nat.sub_zero]
      rw [show j + 4 - 1 = j + 3 by omega, show j + 4 - 2 = j + 2 by omega, recurrence]
      ring
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [closed]
    have : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) := by omega
    rw [this, zpow_natCast]
    push_cast
    ring
