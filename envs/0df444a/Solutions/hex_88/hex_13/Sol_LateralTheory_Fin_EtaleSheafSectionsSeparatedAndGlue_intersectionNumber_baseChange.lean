-- Prove2me | solution 1 for LateralTheory.Fin.EtaleSheafSectionsSeparatedAndGlue.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:41:10.266353+00:00
-- url     : https://prove2.me/submissions/360451e2-4d09-48c8-8d16-2f3e7010dad1

import Definitions.hex_d3.hex_d1.Def_Development_EtaleCohomology_TateTwists_EtaleSheafSectionsGlueOfForgetIsSheaf
import Definitions.hex_8b.hex_d9.Def_Development_EtaleCohomology_TateTwists_EtaleSectionsGlueOverCoverOfComponents
import Theorems.hex_7e.hex_44.Thm_LateralTheory_Fin_EtaleSheafSectionsSeparatedAndGlue_etale_sections_glue_over_cover_of_components

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.EtaleSheafSectionsSeparatedAndGlue
namespace LateralTheory.Fin.EtaleSheafSectionsSeparatedAndGlue
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleSheafSectionsSeparatedAndGlue := etale_sections_glue_over_cover_of_components
end LateralTheory.Fin.EtaleSheafSectionsSeparatedAndGlue
