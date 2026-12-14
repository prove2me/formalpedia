-- Prove2me | solution 1 for ReportDepSP.Honesty.delta_v_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:06:26.436127+00:00
-- url     : https://prove2.me/submissions/364d650f-7351-4c41-a9bd-504b10b8c769

import Mathlib
import Definitions.hex_b1.hex_af.Def_ReportDepSP_Honesty_Setting

open Finset ReportDepSP.Honesty

private lemma state_payoff {n : ℕ} (a : Fin n → Bool) (ha : ∃ s, a s = true)
    (R : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (p : ℝ) :
    ∃ i, a i = true ∧ (∀ j, a j = true → R i ≤ R j) ∧
      (∑ s : Fin n, v s * (if a (R.symm (R s)) = true ∧
        ∀ t : Fin n, t < R s → a (R.symm t) = false then p else 0)) = v i * p := by
  let A := univ.filter (fun s => a s = true)
  have memA (s : Fin n) : s ∈ A ↔ a s = true := by simp [A]
  obtain ⟨k, hk⟩ := ha
  obtain ⟨i, hi, hmin⟩ := exists_min_image A R ⟨k, (memA k).mpr hk⟩
  have hai := (memA i).mp hi
  refine ⟨i, hai, fun j hj => hmin j ((memA j).mpr hj), ?_⟩
  simp only [Equiv.symm_apply_apply]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · have hfirst : ∀ t, t < R i → a (R.symm t) = false := by
      intro t ht
      apply Bool.eq_false_iff.mpr
      intro hat
      have hle := hmin (R.symm t) ((memA _).mpr hat)
      rw [Equiv.apply_symm_apply] at hle
      exact (not_le_of_gt ht) hle
    rw [if_pos ⟨hai, hfirst⟩]
  · intro j _ hji
    rw [if_neg, mul_zero]
    rintro ⟨haj, hearlier⟩
    have hlt : R i < R j :=
      lt_of_le_of_ne (hmin j ((memA j).mpr haj)) (fun h => hji (R.injective h.symm))
    have hfalse := hearlier (R i) hlt
    rw [Equiv.symm_apply_apply, hai] at hfalse
    contradiction

theorem solution {n : ℕ} (P : (Fin n → Bool) → ℝ) (Rt : Equiv.Perm (Fin n))
    (hP0 : ∀ a, 0 ≤ P a) (v : Fin n → ℝ) (hv : Antitone v) :
    0 ≤ ∑ s : Fin n, v s * (matchProb P 1 s - matchProb P Rt (Rt s)) := by
  simp only [mul_sub, sum_sub_distrib, sub_nonneg, matchProb, Finset.mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro a _
  by_cases ha : ∃ s, a s = true
  · obtain ⟨i, _, hmin, htruth⟩ := state_payoff a ha 1 v (P a)
    obtain ⟨j, hj, _, hreport⟩ := state_payoff a ha Rt v (P a)
    have hij : i ≤ j := hmin j hj
    exact hreport.le.trans ((mul_le_mul_of_nonneg_right (hv hij) (hP0 a)).trans htruth.ge)
  · push Not at ha
    simp [ha]
