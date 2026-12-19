-- Prove2me | solution 1 for primeGaps168_seven_factor_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:04:51.719058+00:00
-- url     : https://prove2.me/submissions/f6dcbd1f-3f0b-436b-bbb0-801a407ca8c0

import Mathlib
open Finset
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem solution (s : Fin 7 → ℝ) (c : ℝ) :
    (∑ D ∈ (univ : Finset (Fin 7)).powerset,
      if D.card ≤ 3 then (-1:ℝ)^D.card * (1 - ∑ i ∈ D, s i)
      else if D.card = 4 then c else 0) =
    -20 + 10 * ∑ i, s i + 35*c := by
  let P := (univ : Finset (Fin 7)).powerset
  let E (D : Finset (Fin 7)) := D.card < 1 ∨ D.card = 2
  let O (D : Finset (Fin 7)) := D.card = 1 ∨ D.card = 3
  let B (D : Finset (Fin 7)) := D.card = 4
  let : DecidablePred E := fun D => by unfold E; infer_instance
  let : DecidablePred O := fun D => by unfold O; infer_instance
  let : DecidablePred B := fun D => by unfold B; infer_instance
  have counts : (P.filter E).card = 22 ∧ (P.filter O).card = 42 ∧
      (P.filter B).card = 35 ∧
      ∀ i : Fin 7, ((P.filter E).filter (i ∈ ·)).card = 6 ∧
        ((P.filter O).filter (i ∈ ·)).card = 16 := by
    decide +revert +kernel
  obtain ⟨he,ho,hb,hi⟩ := counts
  have mass (A : Finset (Finset (Fin 7))) :
      (∑ D ∈ A, ∑ i ∈ D, s i) = ∑ i, ((A.filter (i ∈ ·)).card:ℝ) * s i := by
    have hh (D : Finset (Fin 7)) : (∑ i ∈ D, s i) = ∑ i, if i ∈ D then s i else 0 := by
      rw [← sum_filter]; simp
    simp_rw [hh]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  have point (D : Finset (Fin 7)) :
      (if D.card ≤ 3 then (-1:ℝ)^D.card * (1 - ∑ i ∈ D, s i)
      else if D.card = 4 then c else 0) =
      (if E D then 1 - ∑ i ∈ D, s i else 0) -
      (if O D then 1 - ∑ i ∈ D, s i else 0) + (if B D then c else 0) := by
    by_cases hem : D = ∅
    · subst D; norm_num [E,O,B]
    have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hem)
    by_cases hd : D.card ≤ 3
    · have h : D.card = 1 ∨ D.card = 2 ∨ D.card = 3 := by omega
      rcases h with h|h|h <;> norm_num [E,O,B,h,hem]
    have hn : D.card ≠ 1 := by omega
    have ht : D.card ≠ 2 := by omega
    have hu : D.card ≠ 3 := by omega
    simp [E,O,B,hd,hn,ht,hu,hem]
  simp_rw [point]
  rw [sum_add_distrib,sum_sub_distrib,← sum_filter,← sum_filter,← sum_filter,
    sum_sub_distrib,sum_sub_distrib]
  simp only [P] at he ho hb hi
  simp only [mass,sum_const,nsmul_eq_mul,he,ho,hb]
  have hE (i : Fin 7) := (hi i).1
  have hO (i : Fin 7) := (hi i).2
  simp only [hE,hO,← mul_sum]
  push_cast
  ring
