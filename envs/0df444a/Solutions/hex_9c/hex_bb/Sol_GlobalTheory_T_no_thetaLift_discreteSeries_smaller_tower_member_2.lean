-- Prove2me | solution 2 for GlobalTheory.T.no_thetaLift_discreteSeries_smaller_tower_member
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:27:11.228512+00:00
-- url     : https://prove2.me/submissions/b7bb5d93-c448-4685-ba87-c872ce794744

import Mathlib
import Definitions.hex_b4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NoThetaLiftDiscreteSeriesSmallerTowerMember
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_0a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NoThetaLiftDiscreteSeriesSmallerTowerMemberStatement
import Theorems.hex_4d.hex_42.Thm_GlobalTheory_TowerDrop_archimedeanRallisFourth_of_discreteSeriesBlattner


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ X : ProvA, admH1 X → admH2 X → DiscreteSeriesBlattner X → admQ5 X → ArchimedeanRallisFourth X := by
  first | exact @GlobalTheory.TowerDrop.archimedeanRallisFourth_of_discreteSeriesBlattner | exact GlobalTheory.TowerDrop.archimedeanRallisFourth_of_discreteSeriesBlattner | (intros; apply GlobalTheory.TowerDrop.archimedeanRallisFourth_of_discreteSeriesBlattner <;> assumption)
end _root_.GlobalTheory.T
