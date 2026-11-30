-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.ExcSp.etaleSplitExcision_of_cokernel_relative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:09:56.612452+00:00
-- url     : https://prove2.me/submissions/aa50d2ab-3417-4059-ab2d-80e440ed56a6

import Definitions.hex_45.hex_0c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcSpPfCone
import Definitions.hex_67.hex_7b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcSpPfMono
import Theorems.hex_7a.hex_b0.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_leafChainsMono
import Theorems.hex_3e.hex_03.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_etaleSplitExcision_of_mono_cokernel_relative


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcSp
namespace LateralTheory.CohomologicalPurity.Thom.ExcSp
theorem _root_.solution (hK : LeafCokIso) (hR : LeafHsRel) : LateralTheory.CohomologicalPurity.Thom.LeafExcSp :=
  etaleSplitExcision_of_mono_cokernel_relative leafChainsMono hK hR
end LateralTheory.CohomologicalPurity.Thom.ExcSp
