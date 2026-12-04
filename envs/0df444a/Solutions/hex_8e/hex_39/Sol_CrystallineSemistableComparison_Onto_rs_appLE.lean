-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.rs_appLE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:35:23.579082+00:00
-- url     : https://prove2.me/submissions/20de5663-d7b2-4206-be87-cbba40ecedee

import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_94.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_CLBGen
import Definitions.hex_ce.hex_96.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_CLBAlg
import Definitions.hex_33.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_CLBKer
import Definitions.hex_73.hex_64.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_ChartLawsB
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb CLB
variable {K : Type} [CommRing K] {W Z Y : Scheme.{0}}
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution (π : Y ⟶ Z) (V : Z.Opens) (U U' : Y.Opens) (hU : U ≤ π ⁻¹ᵁ V) (h : U' ≤ U) (a : Γ(Z, V)) :
    rs h ((π.appLE V U hU).hom a) = (π.appLE V U' (h.trans hU)).hom a := by
  unfold rs
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
end CrystallineSemistableComparison.Onto
