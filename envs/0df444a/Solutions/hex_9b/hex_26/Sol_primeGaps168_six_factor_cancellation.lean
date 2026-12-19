-- Prove2me | solution 1 for primeGaps168_six_factor_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:37:26.877829+00:00
-- url     : https://prove2.me/submissions/b5ac36c6-0890-4587-923f-9afc6f65aada

import Mathlib
open Finset
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem solution (s : Fin 6 → ℝ) (b c : ℝ) :
    (∑ D ∈ (univ : Finset (Fin 6)).powerset,
      if D.card < 3 ∨ D.card = 3 ∧ 5 ∉ D then
        (-1:ℝ)^D.card * (1 - ∑ i ∈ D, s i)
      else if D.card = 3 then b else if D.card = 4 ∧ 5 ∉ D then c else 0) =
    2 * ∑ i, s i - 6 * s 5 + 10*b + 5*c := by
  let P := (univ : Finset (Fin 6)).powerset
  let E (D : Finset (Fin 6)) := D.card < 1 ∨ D.card = 2
  let O (D : Finset (Fin 6)) := D.card = 1 ∨ D.card = 3 ∧ 5 ∉ D
  let B (D : Finset (Fin 6)) := D.card = 3 ∧ 5 ∈ D
  let C (D : Finset (Fin 6)) := D.card = 4 ∧ 5 ∉ D
  let : DecidablePred E := fun D => by unfold E; infer_instance
  let : DecidablePred O := fun D => by unfold O; infer_instance
  let : DecidablePred B := fun D => by unfold B; infer_instance
  let : DecidablePred C := fun D => by unfold C; infer_instance
  have counts : (P.filter E).card = 16 ∧ (P.filter O).card = 16 ∧
      (P.filter B).card = 10 ∧ (P.filter C).card = 5 ∧
      ∀ i : Fin 6, ((P.filter E).filter (i ∈ ·)).card = 5 ∧
        ((P.filter O).filter (i ∈ ·)).card = if i = 5 then 1 else 7 := by
    decide +revert +kernel
  obtain ⟨he,ho,hb,hc,hi⟩ := counts
  have mass (A : Finset (Finset (Fin 6))) :
      (∑ D ∈ A, ∑ i ∈ D, s i) = ∑ i, ((A.filter (i ∈ ·)).card:ℝ) * s i := by
    have hh (D : Finset (Fin 6)) : (∑ i ∈ D, s i) = ∑ i, if i ∈ D then s i else 0 := by
      rw [← sum_filter]; simp
    simp_rw [hh]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  have point (D : Finset (Fin 6)) :
      (if D.card < 3 ∨ D.card = 3 ∧ 5 ∉ D then
        (-1:ℝ)^D.card * (1 - ∑ i ∈ D, s i)
      else if D.card = 3 then b else if D.card = 4 ∧ 5 ∉ D then c else 0) =
      (if E D then 1 - ∑ i ∈ D, s i else 0) -
      (if O D then 1 - ∑ i ∈ D, s i else 0) +
      (if B D then b else 0) + (if C D then c else 0) := by
    have hd := card_le_univ D
    rw [Fintype.card_fin] at hd
    have casesD : D.card = 0 ∨ D.card = 1 ∨ D.card = 2 ∨ D.card = 3 ∨ D.card = 4 ∨ D.card = 5 ∨ D.card = 6 := by omega
    by_cases hem : D = ∅
    · subst D; norm_num [E,O,B,C]
    have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hem)
    rcases casesD with h|h|h|h|h|h|h
    · omega
    all_goals by_cases ht : 5 ∈ D <;> norm_num [E,O,B,C,h,ht,hem]
  simp_rw [point]
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,← sum_filter,← sum_filter,
    ← sum_filter,← sum_filter,sum_sub_distrib,sum_sub_distrib]
  simp only [P] at he ho hb hc hi
  simp only [mass,sum_const,nsmul_eq_mul,he,ho,hb,hc]
  have diff : (∑ i, (((univ : Finset (Fin 6)).powerset.filter O).filter (i ∈ ·)).card * s i) -
      (∑ i, (((univ : Finset (Fin 6)).powerset.filter E).filter (i ∈ ·)).card * s i) =
      2 * ∑ i, s i - 6 * s 5 := by
    have h5 : 6 * s 5 = ∑ i, if i = (5 : Fin 6) then 6 * s i else 0 := by simp
    rw [← sum_sub_distrib,mul_sum,h5]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [(hi i).1,(hi i).2]
    split_ifs <;> ring
  push_cast
  linarith! only [diff]
