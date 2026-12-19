-- Prove2me | solution 1 for primeGaps168_five_factor_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:00:34.94858+00:00
-- url     : https://prove2.me/submissions/89a4c147-3f6f-4356-a595-c0d81e3f1926

import Mathlib
open Finset
set_option maxHeartbeats 3000000
theorem solution (s : Fin 5 → ℝ) (b c : ℝ) :
    (∑ D ∈ (univ : Finset (Fin 5)).powerset,
      if D.card ≤ 2 then (-1:ℝ)^D.card * (1 - ∑ i ∈ D, s i)
      else if D.card = 3 then b else 0) +
    (∑ U ∈ (univ : Finset (Fin 5)).powerset, ∑ V ∈ (univ \ U).powerset,
      if (0 < U.card ∧ U.card ≤ 2) ∧ (0 < V.card ∧ V.card ≤ 2) ∧
        (0 < ((univ \ U) \ V).card ∧ ((univ \ U) \ V).card ≤ 2)
      then c/6 else 0) =
    6 - 3 * ∑ i, s i + 10*b + 15*c := by
  let P := (univ : Finset (Fin 5)).powerset
  let H (U V : Finset (Fin 5)) : ℕ :=
    if (0 < U.card ∧ U.card ≤ 2) ∧ (0 < V.card ∧ V.card ≤ 2) ∧
        (0 < ((univ \ U) \ V).card ∧ ((univ \ U) \ V).card ≤ 2)
    then 1 else 0
  have hits : ∑ U ∈ P, ∑ V ∈ (univ \ U).powerset, H U V = 90 := by decide +revert +kernel
  have eq (U V : Finset (Fin 5)) :
      (if (0 < U.card ∧ U.card ≤ 2) ∧ (0 < V.card ∧ V.card ≤ 2) ∧
        (0 < ((univ \ U) \ V).card ∧ ((univ \ U) \ V).card ≤ 2)
      then c/6 else 0) = (H U V : ℝ)*(c/6) := by
    unfold H
    split <;> simp
  let C (D : Finset (Fin 5)) : ℤ := if D.card ≤ 2 then (-1)^D.card else 0
  have counts : (∑ D ∈ P, C D) = 6 ∧ (P.filter (·.card = 3)).card = 10 ∧
      ∀ i : Fin 5, (∑ D ∈ P, if i ∈ D then C D else 0) = 3 := by unfold P C; decide +kernel
  have pt (D : Finset (Fin 5)) :
      (if D.card ≤ 2 then (-1:ℝ)^D.card * (1 - ∑ i ∈ D, s i)
      else if D.card = 3 then b else 0) =
      (C D:ℝ) - (∑ i, ((if i ∈ D then C D else 0 : ℤ):ℝ)*s i) +
        (if D.card = 3 then b else 0) := by
    have e : (∑ i, ((if i ∈ D then C D else 0 : ℤ):ℝ)*s i) =
        (C D:ℝ) * ∑ i ∈ D, s i := by simp [ite_mul,mul_sum]
    rw [e]
    by_cases h : D.card ≤ 2
    · simp [C,h,show D.card ≠ 3 by omega]
      ring
    simp [C,h]
  unfold P at hits counts
  simp_rw [eq,← sum_mul,← Nat.cast_sum,hits,pt]
  rw [sum_add_distrib,sum_sub_distrib,← sum_filter,sum_const,sum_comm (s := (univ : Finset (Fin 5)).powerset) (t := univ)]
  simp_rw [← sum_mul,← Int.cast_sum,counts.1,counts.2.1,counts.2.2,← mul_sum]
  norm_num [nsmul_eq_mul]
  ring
