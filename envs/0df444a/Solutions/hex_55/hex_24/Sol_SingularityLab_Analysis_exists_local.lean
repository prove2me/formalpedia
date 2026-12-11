-- Prove2me | solution 1 for SingularityLab.Analysis.exists_local
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:18:10.314812+00:00
-- url     : https://prove2.me/submissions/e3235fc8-101e-476f-96ae-4a2e01b1591e

import Mathlib


section




namespace SingularityLab.Analysis

open Set Metric NNReal Filter Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]



variable [CompleteSpace F] {A : ℝ → F →L[ℝ] F} {a b : ℝ}

/-- Local existence with a uniform step `1 / (2 L)`, `L ≥ max 1 ‖A‖`. -/
private theorem __p2m_sourceProof_1c8631d1719e0dda (hA : ContinuousOn A (Icc a b)) {C : ℝ} (hC : ∀ t ∈ Icc a b, ‖A t‖ ≤ C)
    (hC1 : 1 ≤ C) {s : ℝ} (hs : s ∈ Icc a b) (x : F) :
    ∃ β : ℝ → F, β s = x ∧
      ∀ t ∈ Icc (max a (s - 1 / (2 * C))) (min b (s + 1 / (2 * C))),
        HasDerivWithinAt β (A t (β t))
          (Icc (max a (s - 1 / (2 * C))) (min b (s + 1 / (2 * C)))) t := by
  set δ : ℝ := 1 / (2 * C) with hδ
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC1
  have hδ0 : 0 < δ := by positivity
  set tmin := max a (s - δ)
  set tmax := min b (s + δ)
  have hsub : Icc tmin tmax ⊆ Icc a b := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hs' : s ∈ Icc tmin tmax :=
    ⟨max_le hs.1 (by linarith), le_min hs.2 (by linarith)⟩
  set ρ : ℝ := ‖x‖ + 1
  have hρ : 0 ≤ ρ := by positivity
  set Lb : ℝ := C * (‖x‖ + ρ)
  have hLb : 0 ≤ Lb := by positivity
  have hpl : IsPicardLindelof (fun t y => A t y) (⟨s, hs'⟩ : Icc tmin tmax) x
      ⟨ρ, hρ⟩ 0 ⟨Lb, hLb⟩ ⟨C, hC0.le⟩ := by
    refine ⟨fun t ht => ?_, fun y _ => ?_, fun t ht y hy => ?_, ?_⟩
    · refine LipschitzWith.lipschitzOnWith ?_
      refine LipschitzWith.of_dist_le_mul fun y z => ?_
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact ((A t).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hC t (hsub ht)) (norm_nonneg _))
    · exact (hA.mono hsub).clm_apply continuousOn_const
    · have hy' : ‖y‖ ≤ ‖x‖ + ρ := by
        have := mem_closedBall.1 hy
        rw [dist_eq_norm] at this
        calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
          _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
          _ ≤ ‖x‖ + ρ := by have h' : ‖y - x‖ ≤ ρ := this; linarith
      calc ‖A t y‖ ≤ ‖A t‖ * ‖y‖ := (A t).le_opNorm y
        _ ≤ C * (‖x‖ + ρ) :=
          mul_le_mul (hC t (hsub ht)) hy' (norm_nonneg _) hC0.le
    · simp only [NNReal.coe_zero, sub_zero]
      have h1 : max (tmax - s) (s - tmin) ≤ δ :=
        max_le (by linarith [min_le_right b (s + δ)]) (by linarith [le_max_right a (s - δ)])
      have h2 : Lb * δ ≤ ρ := by
        simp only [Lb, hδ, ρ]
        field_simp
        nlinarith [norm_nonneg x]
      calc Lb * max (tmax - s) (s - tmin) ≤ Lb * δ := mul_le_mul_of_nonneg_left h1 hLb
        _ ≤ ρ := h2
  obtain ⟨β, hβ0, hβ⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨β, hβ0, hβ⟩









end SingularityLab.Analysis

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Analysis.__p2m_sourceProof_1c8631d1719e0dda) := @SingularityLab.Analysis.__p2m_sourceProof_1c8631d1719e0dda
