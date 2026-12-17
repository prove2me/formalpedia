-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a125468
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:31:46.108719+00:00
-- url     : https://prove2.me/submissions/8c36ee00-4307-4d24-bcac-f9ce3c0f5810

import Mathlib
import Definitions.hex_d3.hex_df.Def_Sublemma_Rem_oeis_a125468

set_option autoImplicit false

open Problem
open PowerSeries

namespace OMA.CircularWords11

open Problem Finset PowerSeries

abbrev Digit := Fin 11
abbrev Word (n : ℕ) := Fin n → Digit
abbrev cons {n : ℕ} := @Fin.cons n (fun _ ↦ Digit)
abbrev snoc {n : ℕ} := @Fin.snoc n (fun _ ↦ Digit)

def adjacency : Matrix Digit Digit ℚ := fun u v ↦ if adjOk u v then 1 else 0

def Path {n : ℕ} (u v : Digit) (w : Word n) : Prop :=
  ∀ i : Fin (n + 1), adjOk (snoc (cons u w) v i.castSucc) (snoc (cons u w) v i.succ)

instance {n : ℕ} (u v : Digit) (w : Word n) : Decidable (Path u v w) := by
  unfold Path
  infer_instance

lemma path_empty (u v : Digit) (w : Word 0) : Path u v w ↔ adjOk u v := by
  rw [Path, Fin.forall_fin_one]
  change adjOk (snoc (cons u w) v (0 : Fin 1).castSucc) (snoc (cons u w) v (Fin.last 1)) ↔ _
  rw [show snoc (cons u w) v (Fin.last 1) = v from Fin.snoc_last ..,
    show snoc (cons u w) v (0 : Fin 1).castSucc = u from (Fin.snoc_castSucc ..).trans (Fin.cons_zero ..)]

lemma path_cons {n : ℕ} (u v x : Digit) (w : Word n) :
    Path u v (cons x w) ↔ adjOk u x ∧ Path x v w := by
  unfold Path
  have hs : snoc (cons u (cons x w)) v = cons u (snoc (cons x w) v) :=
    (Fin.cons_snoc_eq_snoc_cons ..).symm
  rw [hs, Fin.forall_fin_succ]
  have hc (i : Fin (n + 1)) : i.succ.castSucc = i.castSucc.succ := rfl
  simp [cons, snoc, hc]

/-- Split the sum over words according to their first digit. -/
lemma split_sum {n : ℕ} (f : Word (n + 1) → ℚ) :
    ∑ w, f w = ∑ x, ∑ w, f (cons x w) := by
  calc
    _ = ∑ p : Digit × Word n, f (cons p.1 p.2) :=
      (Fintype.sum_equiv (Fin.consEquiv _) _ _ fun _ ↦ rfl).symm
    _ = _ := Fintype.sum_prod_type _

lemma path_sum (n : ℕ) (u v : Digit) :
    (∑ w : Word n, (if Path u v w then 1 else 0 : ℚ)) = (adjacency ^ (n + 1)) u v := by
  induction n generalizing u v with
  | zero => simp [path_empty, adjacency]
  | succ n ih =>
    rw [split_sum, pow_succ', Matrix.mul_apply]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases h : adjOk u x <;> simp [path_cons, adjacency, h, ih]

lemma snoc_next {n : ℕ} (w : Word (n + 1)) (i : Fin (n + 1)) :
    snoc w (w 0) i.succ = w ⟨(i.val + 1) % (n + 1), Nat.mod_lt _ (by omega)⟩ := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [snoc]
  · change snoc w (w 0) j.succ.castSucc = _
    rw [show snoc w (w 0) j.succ.castSucc = w j.succ from Fin.snoc_castSucc ..]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt j.succ.isLt).symm

lemma path_cycle {n : ℕ} (u : Digit) (w : Word n) : Path u u w ↔ isValid _ (cons u w) := by
  unfold Path isValid
  apply forall_congr'
  intro i
  have h := snoc_next (cons u w) i
  simpa only [snoc, cons, Fin.cons_zero, Fin.snoc_castSucc] using
    congrArg (adjOk (cons u w i)) h |>.to_iff

/-- Closing a path at its first digit counts the circular words by a matrix trace. -/
lemma count_as_trace (n : ℕ) : (a (n + 1) : ℚ) = Matrix.trace (adjacency ^ (n + 1)) := by
  rw [a, natCast_card_filter, split_sum]
  change _ = ∑ x, (adjacency ^ (n + 1)) x x
  simp_rw [← path_cycle, path_sum]

lemma matrix_relation : adjacency ^ 4 = (11 : ℚ) • adjacency ^ 3 - adjacency ^ 2 - (9 : ℚ) • adjacency := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

lemma rational_recurrence (k : ℕ) : (a (k + 4) : ℚ) = 11 * a (k + 3) - a (k + 2) - 9 * a (k + 1) := by
  rw [count_as_trace (k + 3), count_as_trace (k + 2), count_as_trace (k + 1), count_as_trace k]
  simpa only [mul_sub, mul_smul_comm, ← pow_add, ← pow_succ,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] using
    congrArg (fun A ↦ Matrix.trace (adjacency ^ k * A)) matrix_relation

lemma v0 : a 0 = 1 := by decide +kernel
lemma v1 : a 1 = 11 := by decide +kernel
lemma v2 : a 2 = 119 := by decide +kernel
lemma v3 : a 3 = 1271 := by decide +kernel

lemma integer_recurrence (n : ℕ) (hn : 4 ≤ n) :
    (a n : ℤ) = 11 * a (n - 1) - a (n - 2) - 9 * a (n - 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  exact_mod_cast rational_recurrence k

end OMA.CircularWords11

open OMA.CircularWords11 Problem PowerSeries in
theorem solution :
    (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 - 10 * X - 9 * X ^ 2)) =
      1 - X ^ 2 - 18 * X ^ 3) ∧
    (∀ n : ℕ, 1 ≤ n → (a n : ℝ) = 1 + (5 - Real.sqrt 34) ^ n + (5 + Real.sqrt 34) ^ n) ∧
    (∀ n : ℕ, 4 ≤ n → (a n : ℤ) = 11 * a (n - 1) - a (n - 2) - 9 * a (n - 3)) := by
  refine ⟨?_, ?_, integer_recurrence⟩
  · let F : PowerSeries ℚ := PowerSeries.mk (fun n => (a n : ℚ))
    change F * _ = _
    rw [show F * ((1 - X) * (1 - 10 * X - 9 * X ^ 2)) =
      F - C 11 * (X ^ 1 * F) + X ^ 2 * F + C 9 * (X ^ 3 * F) by simp only [map_ofNat]; ring]
    nth_rw 1 [show (18 : PowerSeries ℚ) = C 18 by simp only [map_ofNat]]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_one, F, coeff_mk]
    by_cases h : 4 ≤ n
    · have hr := integer_recurrence n h
      have H : (a n : ℚ) = 11 * a (n - 1) - a (n - 2) - 9 * a (n - 3) := by exact_mod_cast hr
      simp only [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
        if_pos (show 3 ≤ n by omega), if_neg (show n ≠ 0 by omega),
        if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega), mul_zero, sub_zero]
      linarith
    · interval_cases n <;> norm_num [v0, v1, v2, v3]
  · intro n hn
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 34)
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h : 4 ≤ n
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
        have hr : (a (k + 4) : ℝ) = 11 * a (k + 3) - a (k + 2) - 9 * a (k + 1) := by
          exact_mod_cast integer_recurrence (k + 4) h
        rw [hr, ih (k + 3) (by omega) (by omega), ih (k + 2) (by omega) (by omega),
          ih (k + 1) (by omega) (by omega)]
        -- The two nontrivial roots satisfy the characteristic cubic.
        have step (r : ℝ) (e : r ^ 3 - 11 * r ^ 2 + r + 9 = 0) :
            r ^ (k + 4) = 11 * r ^ (k + 3) - r ^ (k + 2) - 9 * r ^ (k + 1) := by
          simp only [pow_add]
          linear_combination r ^ k * r * e
        linarith [step (5 - Real.sqrt 34) (by linear_combination (4 - Real.sqrt 34) * hs),
          step (5 + Real.sqrt 34) (by linear_combination (4 + Real.sqrt 34) * hs)]
      · interval_cases n <;> norm_num [v1, v2, v3] <;> nlinarith [hs]
