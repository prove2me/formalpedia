-- Prove2me | solution 1 for LateralTheory.Fin.EtaleFreeSheafUniversalProperty.etale_free_module_cohomology_hom_of_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:32:14.620139+00:00
-- url     : https://prove2.me/submissions/917c6760-6510-422f-953a-1a88391bbbb2

import Definitions.hex_99.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleFreeSheafHomUniversalPropertyHolds
import Definitions.hex_73.hex_88.Def_Development_EtaleCohomology_TateTwists_EtaleFreeModuleCohomologyHomOfComponents
import Theorems.hex_9f.hex_5c.Thm_LateralTheory_EtaleFoundations_etale_free_sheaf_hom_universal_property_holds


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
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleFreeSheafUniversalProperty := by
  apply LateralTheory.EtaleFoundations.etale_free_sheaf_hom_universal_property_holds
end LateralTheory.Fin.EtaleFreeSheafUniversalProperty
