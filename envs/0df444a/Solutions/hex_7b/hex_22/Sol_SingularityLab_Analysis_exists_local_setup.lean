-- Prove2me | solution 1 for SingularityLab.Analysis.exists_local_setup
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:18:56.117976+00:00
-- url     : https://prove2.me/submissions/38389812-e2ad-4111-a7b3-b4293fce83dc

import Mathlib
import Theorems.hex_e5.hex_d1.Thm_SingularityLab_Analysis_exists_flow_mem_closedBall

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis

section




namespace SingularityLab.Analysis

open Set Metric Filter Topology Function intervalIntegral MeasureTheory
open scoped NNReal

section PL

open ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E → E} {tmin tmax : ℝ} {t₀ : Icc tmin tmax} {x₀ : E} {a r L K : ℝ≥0}



end PL

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Common local flow** of a `C¹` field: common ball `closedBall x₀ r` of initial points, common
interval `[t₀−T, t₀+T]`, values in `closedBall x₀ R ⊆ W`, `‖Df‖ ≤ C` there, Lipschitz dependence
on the initial point. -/
private theorem __p2m_sourceProof_7ff3bc30c07b6838 {f : F → F} {W : Set F} (hW : IsOpen W) (hf : ContDiffOn ℝ 1 f W)
    {x₀ : F} (hx₀ : x₀ ∈ W) (t₀ : ℝ) :
    ∃ R > (0 : ℝ), ∃ r > (0 : ℝ), ∃ T > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      closedBall x₀ R ⊆ W ∧ r < R ∧ (∀ y ∈ closedBall x₀ R, ‖fderiv ℝ f y‖ ≤ C) ∧
      ∃ α : F → ℝ → F, (∀ x ∈ closedBall x₀ r, α x t₀ = x ∧
        ∀ t ∈ Icc (t₀ - T) (t₀ + T),
          HasDerivWithinAt (α x) (f (α x t)) (Icc (t₀ - T) (t₀ + T)) t ∧
            α x t ∈ closedBall x₀ R) ∧
        ∃ L' : ℝ≥0, ∀ t ∈ Icc (t₀ - T) (t₀ + T), LipschitzOnWith L' (α · t) (closedBall x₀ r) := by
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW x₀ hx₀
  set R := ε / 2 with hRdef
  have hR : 0 < R := by positivity
  have hRW : closedBall x₀ R ⊆ W := (closedBall_subset_ball (by linarith)).trans hεW
  have hcpt : IsCompact (closedBall x₀ R) := isCompact_closedBall x₀ R
  have hDf : ContinuousOn (fderiv ℝ f) W := hf.continuousOn_fderiv_of_isOpen hW le_rfl
  obtain ⟨C₀, hC₀⟩ := hcpt.exists_bound_of_continuousOn (hDf.mono hRW)
  obtain ⟨L₀, hL₀⟩ := hcpt.exists_bound_of_continuousOn (hf.continuousOn.mono hRW)
  set C := max C₀ 0
  set L := max L₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hL : 0 ≤ L := le_max_right _ _
  have hCb : ∀ y ∈ closedBall x₀ R, ‖fderiv ℝ f y‖ ≤ C := fun y hy =>
    (hC₀ y hy).trans (le_max_left _ _)
  have hLb : ∀ y ∈ closedBall x₀ R, ‖f y‖ ≤ L := fun y hy => (hL₀ y hy).trans (le_max_left _ _)
  have hlip : LipschitzOnWith (Real.toNNReal C) f (closedBall x₀ R) := by
    refine (convex_closedBall x₀ R).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := fderiv ℝ f) (fun y hy => ?_) (fun y hy => ?_)
    · exact ((hf.differentiableOn one_ne_zero y (hRW hy)).differentiableAt
        (hW.mem_nhds (hRW hy))).hasFDerivAt.hasFDerivWithinAt
    · rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hC]
      exact hCb y hy
  set T := R / (2 * (L + 1)) with hTdef
  have hT : 0 < T := by positivity
  have hLT : L * T ≤ R - R / 2 := by
    rw [hTdef]
    have h1 : L / (L + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    calc L * (R / (2 * (L + 1))) = L / (L + 1) * (R / 2) := by field_simp
      _ ≤ 1 * (R / 2) := by gcongr
      _ = R - R / 2 := by ring
  have hPL : IsPicardLindelof (fun _ => f) (tmin := t₀ - T) (tmax := t₀ + T)
      ⟨t₀, by constructor <;> linarith⟩ x₀ ⟨R, hR.le⟩ ⟨R / 2, by positivity⟩ ⟨L, hL⟩
      (Real.toNNReal C) := by
    apply IsPicardLindelof.of_time_independent
    · intro y hy; exact hLb y hy
    · exact hlip
    · have : max (t₀ + T - t₀) (t₀ - (t₀ - T)) = T := by
        rw [show t₀ + T - t₀ = T by ring, show t₀ - (t₀ - T) = T by ring, max_self]
      rw [this]; exact hLT
  obtain ⟨α, hα, L', hL'⟩ := exists_flow_mem_closedBall hPL
  refine ⟨R, hR, R / 2, by positivity, T, hT, C, hC, hRW, by linarith, hCb, α,
    fun x hx => ?_, L', hL'⟩
  obtain ⟨h0, ht⟩ := hα x hx
  exact ⟨h0, ht⟩

end SingularityLab.Analysis

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Analysis.__p2m_sourceProof_7ff3bc30c07b6838) := @SingularityLab.Analysis.__p2m_sourceProof_7ff3bc30c07b6838
