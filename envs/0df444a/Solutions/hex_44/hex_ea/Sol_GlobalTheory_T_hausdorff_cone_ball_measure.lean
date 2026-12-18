-- Prove2me | solution 1 for GlobalTheory.T.hausdorff_cone_ball_measure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T04:22:11.941797+00:00
-- url     : https://prove2.me/submissions/a94cf7fa-c83b-475c-92ff-33353519d0e1

import Mathlib
import Definitions.hex_61.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HausdorffConeBallMeasure
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter
import Definitions.hex_2b.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussianProjectionConeCoareaStatement
import Definitions.hex_e1.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussianProjectionBallIndicatorStatement
import Definitions.hex_5d.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HausdorffConeBallMeasureStatement
import Theorems.hex_d0.hex_e6.Thm_GlobalTheory_CompanionTheory_Relay_hausdorff_cone_ball_measure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ n m : ℕ, 0 < m → m ≤ n → ∃ K : ℝ≥0∞, 0 < K ∧ K < ⊤ ∧
  ∀ (h : HermNorm n) (J : Ideal (MvPolynomial (Fin n) ℂ)), IsProjPrime J → (∀ᵐ π : Fin m → Fin n → ℂ, ∀ᵐ w : EuclideanSpace ℂ (Fin m), fibreCount h J π w ≠ ⊤) →
  ∀ A : Set (EuclideanSpace ℂ (Fin n)), MeasurableSet A → (∀ y ∈ A, ∀ t : ℝ, 0 < t → t • y ∈ A) →
    (Measure.hausdorffMeasure ((2 * m : ℕ) : ℝ)) {y : EuclideanSpace ℂ (Fin n) | ‖y‖ < 1 ∧ y ∈ coneSet h J ∩ A} < ⊤ →
    ∫⁻ π : Fin m → Fin n → ℂ, matGauss π * ∫⁻ w in (Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1), cntOver (coneSet h J ∩ A) π w =
      K * (Measure.hausdorffMeasure ((2 * m : ℕ) : ℝ)) {y : EuclideanSpace ℂ (Fin n) | ‖y‖ < 1 ∧ y ∈ coneSet h J ∩ A} := by
  first | exact @GlobalTheory.CompanionTheory.Relay.hausdorff_cone_ball_measure | exact GlobalTheory.CompanionTheory.Relay.hausdorff_cone_ball_measure | (intros; apply GlobalTheory.CompanionTheory.Relay.hausdorff_cone_ball_measure <;> assumption)
end _root_.GlobalTheory.T
