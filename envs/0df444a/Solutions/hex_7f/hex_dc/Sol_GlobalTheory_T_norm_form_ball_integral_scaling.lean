-- Prove2me | solution 1 for GlobalTheory.T.norm_form_ball_integral_scaling
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:40:44.056483+00:00
-- url     : https://prove2.me/submissions/0352198b-e8a7-472d-aae0-696ee6069391

import Mathlib
import Definitions.hex_93.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormFormBallIntegralScaling
import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_a4.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormFormBallIntegralScalingStatement
import Theorems.hex_cd.hex_9a.Thm_GlobalTheory_CompanionTheory_WeilGaussScale_integral_valBall_dilation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
open scoped ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ForEF fun F _ _ _ _ _ _ _ E _ _ _ _ _ _ _ χ σ η => ∀ (t : Eˣ) (n : ℤ),
  ∫ u in (valBall E n : Set E), (χ (Algebra.norm F (t : E) * Algebra.norm F u) : ℂ) ∂muE E χ =
    (((modulus (Algebra.norm F (t : E)) : ℝ)⁻¹ : ℝ) : ℂ) *
      ∫ u in (valBall E (n + ord (t : E)) : Set E), (χ (Algebra.norm F u) : ℂ) ∂muE E χ := by
  first | exact @GlobalTheory.CompanionTheory.WeilGaussScale.integral_valBall_dilation | exact GlobalTheory.CompanionTheory.WeilGaussScale.integral_valBall_dilation | (intros; apply GlobalTheory.CompanionTheory.WeilGaussScale.integral_valBall_dilation <;> assumption)
end _root_.GlobalTheory.T
