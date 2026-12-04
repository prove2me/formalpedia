-- Prove2me | solution 1 for GlobalTheory.FBDescent.nc_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:39:05.671255+00:00
-- url     : https://prove2.me/submissions/225520f3-59b5-4e06-83aa-119ad498b062

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_b4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CanonGaugeNabValBaseChange
import Definitions.hex_b1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartFormalBiext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FBDescent
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.FBMap
variable {R k : Type} [CommRing R] [CommRing k] {f : R →+* k} {d : ℕ}
namespace GlobalTheory.FBDescent
theorem _root_.solution (hf : Function.Injective f) {n : ℕ} {a : Pt R n d} (h : NoConst (mapPt f a)) :
    NoConst a := fun i => by
  apply hf
  have := h i
  rw [mapPt, MvPowerSeries.constantCoeff_map] at this
  rw [this, map_zero]
end GlobalTheory.FBDescent
