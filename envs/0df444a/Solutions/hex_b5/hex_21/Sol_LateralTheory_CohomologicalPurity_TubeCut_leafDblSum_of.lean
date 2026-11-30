-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.leafDblSum_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:44:13.892942+00:00
-- url     : https://prove2.me/submissions/6fd3e66c-cc41-4470-8847-f780696d31e3

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_46.hex_fc.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsSumPfR
import Theorems.hex_c1.hex_b0.Thm_LateralTheory_CohomologicalPurity_TubeCut_leafDiscSumH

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
theorem _root_.solution (hP : LeafPbSum) : LeafDblSum := fun X U A E c hc π π' h =>
  ⟨dbl_cofan _ _ (hP X U A E c hc π π' h).some (leafDiscSumH A E c hc).some⟩
end LateralTheory.CohomologicalPurity.TubeCut
