-- Prove2me | solution 1 for GlobalTheory.T.norm_form_ball_integral_stabilizes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:39:45.508701+00:00
-- url     : https://prove2.me/submissions/e6689cd5-5a7c-4199-bbd0-e58bea8fac14

import Mathlib
import Definitions.hex_72.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormFormBallIntegralStabilizes
import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_0a.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormFormBallIntegralStabilizesStatement
import Theorems.hex_dd.hex_44.Thm_GlobalTheory_CompanionTheory_WeilSB_ballIntegral_stable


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
theorem _root_.solution : (ForEF fun F _ _ _ _ _ _ _ E _ _ _ _ _ _ _ χ σ η => ∀ (a : Fˣ), ∀ Φ ∈ SBE E, ∃ n₀ : ℤ, ∀ n ≤ n₀,
  ∫ u, (χ ((a : F) * Algebra.norm F u) : ℂ) * FTE E χ σ Φ u ∂muE E χ =
    (∫ u in (valBall E n : Set E), (χ ((a : F) * Algebra.norm F u) : ℂ) ∂muE E χ) *
      ∫ z, (χ (-(Algebra.norm F z) / a) : ℂ) * Φ z ∂muE E χ) → ForEF fun F _ _ _ _ _ _ _ E _ _ _ _ _ _ _ χ σ η => ∀ (a : Fˣ), ∃ (c : ℂ) (n₀ : ℤ), ∀ n ≤ n₀,
  ∫ u in (valBall E n : Set E), (χ ((a : F) * Algebra.norm F u) : ℂ) ∂muE E χ = c := by
  first | exact @GlobalTheory.CompanionTheory.WeilSB.ballIntegral_stable | exact GlobalTheory.CompanionTheory.WeilSB.ballIntegral_stable | (intros; apply GlobalTheory.CompanionTheory.WeilSB.ballIntegral_stable <;> assumption)
end _root_.GlobalTheory.T
