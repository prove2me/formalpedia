-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.isVanishingOn_prinOp_add_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:27:37.814245+00:00
-- url     : https://prove2.me/submissions/b541d00f-3cbb-440b-93c0-6662358c3b5c

import Mathlib
import Definitions.hex_7a.hex_e0.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocal
import Definitions.hex_03.hex_11.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_1f.hex_c0.Thm_GroundTheory_Automorphic_Sobolev_bump_eq_one
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_f6.hex_2f.Thm_GroundTheory_Automorphic_Sobolev_isVanishingOn_add
import Theorems.hex_e1.hex_4e.Thm_GroundTheory_Automorphic_Sobolev_isVanishingOn_neg
import Theorems.hex_40.hex_22.Thm_GroundTheory_Automorphic_Sobolev_isVanishingOn_smul
import Theorems.hex_85.hex_e0.Thm_GroundTheory_Automorphic_Sobolev_isVanishingOn_smulLeftCLM_sub
import Theorems.hex_77.hex_ca.Thm_GroundTheory_Automorphic_Sobolev_isVanishingOn_sub
import Theorems.hex_0d.hex_c2.Thm_GroundTheory_Automorphic_Sobolev_isVanishingOn_zero
import Theorems.hex_7d.hex_c2.Thm_GroundTheory_Automorphic_Sobolev_smulLeftCLM_schwartz_mul
import Theorems.hex_31.hex_4a.Thm_GroundTheory_Automorphic_Sobolev_smulLeftCLM_schwartz_sub_smul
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
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {m n : ℕ} (a : Fin n → 𝓢(E, ℂ)) (w : Fin n → Fin m → E)
    (N : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ)) (x₀ : E) {δ : ℝ} (hδ : 0 < δ) (u : 𝓢'(E, ℂ)) :
    Distribution.IsVanishingOn ((prinOp a w + N) u - (P0 a w x₀ u + locM a w N x₀ hδ u))
      (Metric.ball x₀ δ) := by
  have hb : ∀ z : 𝓢'(E, ℂ), Distribution.IsVanishingOn
      (z - smulLeftCLM ℂ (bump x₀ hδ : E → ℂ) z) (Metric.ball x₀ δ) := fun z ↦ by
    have := isVanishingOn_smulLeftCLM_sub (bump x₀ hδ).hasTemperateGrowth
      (V := Metric.ball x₀ δ) (fun x hx ↦ bump_eq_one x₀ hδ (Metric.ball_subset_closedBall hx)) z
    have h2 := isVanishingOn_neg this
    rwa [neg_sub] at h2
  have e : (prinOp a w + N) u - (P0 a w x₀ u + locM a w N x₀ hδ u) =
      ∑ i, ((smulLeftCLM ℂ (a i : E → ℂ) (∂^{w i} u) -
          smulLeftCLM ℂ (bump x₀ hδ : E → ℂ) (smulLeftCLM ℂ (a i : E → ℂ) (∂^{w i} u))) -
        a i x₀ • (∂^{w i} u - smulLeftCLM ℂ (bump x₀ hδ : E → ℂ) (∂^{w i} u))) +
      (N u - smulLeftCLM ℂ (bump x₀ hδ : E → ℂ) (N u)) := by
    simp only [add_apply, locM, P0, prinOp, constOp, sum_apply, ContinuousLinearMap.comp_apply,
      smul_apply, iteratedLineDerivOpCLM_apply, locCoeff, smulLeftCLM_schwartz_sub_smul,
      smulLeftCLM_schwartz_mul, smul_sub]
    simp only [Finset.sum_sub_distrib]
    abel
  rw [e]
  have hsum : ∀ S : Finset (Fin n), Distribution.IsVanishingOn ((∑ i ∈ S,
      ((smulLeftCLM ℂ (a i : E → ℂ) (∂^{w i} u) -
          smulLeftCLM ℂ (bump x₀ hδ : E → ℂ) (smulLeftCLM ℂ (a i : E → ℂ) (∂^{w i} u))) -
        a i x₀ • (∂^{w i} u - smulLeftCLM ℂ (bump x₀ hδ : E → ℂ) (∂^{w i} u))) : 𝓢'(E, ℂ)))
      (Metric.ball x₀ δ) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simpa using isVanishingOn_zero _
    | insert i S hi ih =>
      rw [Finset.sum_insert hi]
      exact isVanishingOn_add (isVanishingOn_sub (hb _) (isVanishingOn_smul _ (hb _))) ih
  exact isVanishingOn_add (hsum _) (hb _)
end GroundTheory.Automorphic.Sobolev
