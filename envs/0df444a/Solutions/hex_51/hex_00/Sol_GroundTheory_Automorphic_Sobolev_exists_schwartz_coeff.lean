-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.exists_schwartz_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:48:10.351421+00:00
-- url     : https://prove2.me/submissions/a61dc9c9-99db-4429-b7ba-6e00576d4806

import Mathlib
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
import Definitions.hex_82.hex_e9.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticDiffOp
import Theorems.hex_13.hex_ce.Thm_GroundTheory_Automorphic_Sobolev_cutMul_apply
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_1f.hex_c0.Thm_GroundTheory_Automorphic_Sobolev_bump_eq_one
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_cd.hex_fb.Thm_GroundTheory_Automorphic_Sobolev_tsupport_bump
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {A : Finset (Fin n → ℕ)} {a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ}
    (ha : ∀ α ∈ A, ContDiffOn ℝ ∞ (a α) Ω) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) :
    ∃ r > 0, Metric.closedBall x₀ (2 * r) ⊆ Ω ∧ ∃ b : (Fin n → ℕ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ∀ α ∈ A, ∀ y ∈ Metric.closedBall x₀ r, b α y = a α y := by
  classical
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
  have hr : 0 < ε / 4 := by positivity
  have hsub : Metric.closedBall x₀ (2 * (ε / 4)) ⊆ Ω := fun y hy ↦ hball (by
    rw [Metric.mem_closedBall] at hy; rw [Metric.mem_ball]; linarith)
  have hχΩ : tsupport (bump x₀ hr : EuclideanSpace ℝ (Fin n) → ℂ) ⊆ Ω :=
    (tsupport_bump x₀ hr).trans hsub
  have hχc : HasCompactSupport (bump x₀ hr : EuclideanSpace ℝ (Fin n) → ℂ) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall x₀ _) (isClosed_tsupport _)
      (tsupport_bump x₀ hr)
  refine ⟨ε / 4, hr, hsub, fun α ↦ if h : α ∈ A then cutMul hΩ (ha α h) (bump x₀ hr) hχc hχΩ else 0,
    fun α hα y hy ↦ ?_⟩
  simp only [dif_pos hα]
  rw [cutMul_apply, bump_eq_one x₀ hr hy, one_mul]
end GroundTheory.Automorphic.Sobolev
