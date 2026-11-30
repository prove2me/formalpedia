-- Prove2me | solution 1 for LateralTheory.Fin.EtaleFreeSheafUniversalProperty.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:34:33.022637+00:00
-- url     : https://prove2.me/submissions/81967d5b-da57-456f-8788-883a507ff4a8

import Definitions.hex_99.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleFreeSheafHomUniversalPropertyHolds
import Definitions.hex_73.hex_88.Def_Development_EtaleCohomology_TateTwists_EtaleFreeModuleCohomologyHomOfComponents
import Theorems.hex_98.hex_4e.Thm_LateralTheory_Fin_EtaleFreeSheafUniversalProperty_etale_free_module_cohomology_hom_of_components

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.EtaleFreeSheafUniversalProperty
namespace LateralTheory.Fin.EtaleFreeSheafUniversalProperty
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleFreeSheafUniversalProperty := etale_free_module_cohomology_hom_of_components
end LateralTheory.Fin.EtaleFreeSheafUniversalProperty
