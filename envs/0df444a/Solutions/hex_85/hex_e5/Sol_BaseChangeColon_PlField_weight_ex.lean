-- Prove2me | solution 1 for BaseChangeColon.PlField.weight_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:03:04.668635+00:00
-- url     : https://prove2.me/submissions/23a0a72e-5cef-4909-8a82-0b8ebc998068

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_4f.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PEventualValueFacts
import Definitions.hex_a0.hex_0b.Def_Development_WeilBound_CoreStatements_IdealCycleValues_IntNumLComapBaseExtension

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
open BaseChangeColon BaseChangeColon.PlField
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
namespace BaseChangeColon.PlField
theorem _root_.solution (c : ∀ k, ι k) (n : ℕ) :
    Finsupp.weight (blockWeight ι) (ex c n) = fun _ => n := by
  funext k
  rw [ex, map_sum, Finset.sum_apply]
  simp only [Finsupp.weight_apply, Finsupp.sum_single_index, zero_smul, blockWeight, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul]
  simp
end BaseChangeColon.PlField
