-- Prove2me | solution 1 for LateralTheory.Fin.EtaleSheafSectionsSeparatedAndGlue.etale_sections_glue_over_cover_of_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:36:36.844138+00:00
-- url     : https://prove2.me/submissions/eafd3fc2-cda6-4d35-927e-0f13fc9f1410

import Definitions.hex_d3.hex_d1.Def_Development_EtaleCohomology_TateTwists_EtaleSheafSectionsGlueOfForgetIsSheaf
import Definitions.hex_8b.hex_d9.Def_Development_EtaleCohomology_TateTwists_EtaleSectionsGlueOverCoverOfComponents
import Theorems.hex_4f.hex_e7.Thm_LateralTheory_EtaleFoundations_etale_sheaf_sections_glue_of_forget_isSheaf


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
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleSheafSectionsSeparatedAndGlue := by
  apply LateralTheory.EtaleFoundations.etale_sheaf_sections_glue_of_forget_isSheaf
end LateralTheory.Fin.EtaleSheafSectionsSeparatedAndGlue
