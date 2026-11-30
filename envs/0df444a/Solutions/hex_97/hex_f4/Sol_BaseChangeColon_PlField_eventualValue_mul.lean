-- Prove2me | solution 1 for BaseChangeColon.PlField.eventualValue_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:04:57.859473+00:00
-- url     : https://prove2.me/submissions/f74d080f-2e75-4019-a161-82bcbf83a170

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_4f.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PEventualValueFacts
import Definitions.hex_a0.hex_0b.Def_Development_WeilBound_CoreStatements_IdealCycleValues_IntNumLComapBaseExtension
import Theorems.hex_09.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_EventualValueFacts_proof_11bc4474d04d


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
variable {K : Type}
namespace BaseChangeColon.PlField
theorem _root_.solution {c : ℤ} (hc : c ≠ 0) {f g : (K → ℤ) → ℤ}
    (h : ∀ᶠ m in Filter.atTop, f m = c * g m) : eventualValue f = c * eventualValue g := by
  by_cases hg : ∃ v, ∀ᶠ m in Filter.atTop, g m = v
  · obtain ⟨v, hv⟩ := hg
    rw [(EventualValueFacts.proof K g v 0).1 hv]
    refine (EventualValueFacts.proof K f (c * v) 0).1 ?_
    filter_upwards [h, hv] with m h1 h2
    rw [h1, h2]
  · have hf : ¬ ∃ v, ∀ᶠ m in Filter.atTop, f m = v := by
      rintro ⟨v, hv⟩
      refine hg ⟨v / c, ?_⟩
      filter_upwards [h, hv] with m h1 h2
      rw [← h2, h1, Int.mul_ediv_cancel_left _ hc]
    rw [eventualValue, eventualValue, dif_neg hg, dif_neg hf, mul_zero]
end BaseChangeColon.PlField
