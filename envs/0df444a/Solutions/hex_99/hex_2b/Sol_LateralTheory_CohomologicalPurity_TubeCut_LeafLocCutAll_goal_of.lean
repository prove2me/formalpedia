-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.LeafLocCutAll.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:53:55.10038+00:00
-- url     : https://prove2.me/submissions/7cc1ac44-173f-46ec-a0d4-d7fa58c0404a

import Definitions.hex_7b.hex_d3.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocCut
import Definitions.hex_0e.hex_bb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocCutAug
import Theorems.hex_92.hex_d3.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafLocCutAug_goal_of
import Theorems.hex_5e.hex_3c.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafLocCut_goal_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
namespace LateralTheory.CohomologicalPurity.TubeCut
namespace LeafLocCutAll
theorem _root_.solution (hb : EtaleLocBase) (hq : LeafQisLocal) (hl : LeafAugLocal) : LeafLoc :=
  LeafLocCut.goal_of hb (LeafLocCutAug.goal_of hq hl)
end LeafLocCutAll
end LateralTheory.CohomologicalPurity.TubeCut
