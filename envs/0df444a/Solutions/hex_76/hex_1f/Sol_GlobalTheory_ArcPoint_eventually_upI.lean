-- Prove2me | solution 1 for GlobalTheory.ArcPoint.eventually_upI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:20:18.394123+00:00
-- url     : https://prove2.me/submissions/2828d87d-0d96-4b64-8d5b-dbcb21ab933d

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_20.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ChartCoordinatesHasSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPoint
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Conv GlobalTheory.Points
open scoped LaurentSeries PowerSeries
namespace GlobalTheory.ArcPoint
theorem _root_.solution {p : ℂ → Prop} : (∀ᶠ w in upI, p w) ↔ ∃ T : ℝ, ∀ w : ℂ, T < w.im → p w := by
  rw [upI, eventually_comap]
  constructor
  · intro h
    obtain ⟨T, hT⟩ := eventually_atTop.1 h
    exact ⟨T, fun w hw => hT _ hw.le w rfl⟩
  · rintro ⟨T, hT⟩
    filter_upwards [eventually_gt_atTop T] with t ht w hw using hT w (hw ▸ ht)
end GlobalTheory.ArcPoint
