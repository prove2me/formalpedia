-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.ExcSp.etale_relative_cohomology_iso_of_cone_and_double_cokernel_isos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:07:31.397008+00:00
-- url     : https://prove2.me/submissions/ed6f2598-4ecd-4ac5-8a40-49bcc129d490

import Definitions.hex_98.hex_1a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsRelPf
import Definitions.hex_1c.hex_9f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsRelPfSplit
import Theorems.hex_ab.hex_19.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_leafConeSplit
import Theorems.hex_fd.hex_81.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_leafDblConeQI_of
import Theorems.hex_f5.hex_5e.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_leafHsRel_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex Pretriangulated
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcSp
namespace LateralTheory.CohomologicalPurity.Thom.ExcSp
theorem _root_.solution (hC : LeafConeCok) (hK : LeafDblCok) : LeafHsRel :=
  leafHsRel_of (leafDblConeQI_of hC hK) leafConeSplit
end LateralTheory.CohomologicalPurity.Thom.ExcSp
