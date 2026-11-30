-- Prove2me | solution 1 for GlobalTheory.T.log_integral_congr_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:26:54.718443+00:00
-- url     : https://prove2.me/submissions/0fbd8811-eec8-449f-992b-9f18e02bd409

import Mathlib
import Definitions.hex_af.hex_65.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LogIntegralCongrSmul
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_9d.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LogIntegralCongrSmulStatement
import Theorems.hex_6c.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_Num_ptsIntegral_congr_and_homog


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι ℤ)) (e : ℕ) (φ : Fin e → ((Σ k, ι k) → ℂ) → ℝ), (∀ g g' : ((Σ k, ι k) → ℂ) → ℝ, (∀ z ∈ mcPts P, g z = g' z) → ptsIntegral P φ g = ptsIntegral P φ g') ∧ ∀ (c : ℝ) (g : ((Σ k, ι k) → ℂ) → ℝ), ptsIntegral P φ (fun z => c * g z) = c * ptsIntegral P φ g := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Num.ptsIntegral_congr_and_homog | exact GlobalTheory.CompanionTheory.Ar.Num.ptsIntegral_congr_and_homog | (intros; apply GlobalTheory.CompanionTheory.Ar.Num.ptsIntegral_congr_and_homog <;> assumption)
end _root_.GlobalTheory.T
