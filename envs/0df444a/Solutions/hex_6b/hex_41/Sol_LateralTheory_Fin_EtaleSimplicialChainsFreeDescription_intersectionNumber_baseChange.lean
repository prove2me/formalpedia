-- Prove2me | solution 1 for LateralTheory.Fin.EtaleSimplicialChainsFreeDescription.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:10:16.276378+00:00
-- url     : https://prove2.me/submissions/5e3a5c26-65b6-4e44-ac87-93568fdf8503

import Definitions.hex_0d.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialChainsBasicPropertiesHold
import Definitions.hex_11.hex_cb.Def_Development_EtaleCohomology_TateTwists_EtaleCochainComplexBasicPropertiesOfComponents
import Theorems.hex_81.hex_d4.Thm_LateralTheory_Fin_EtaleSimplicialChainsFreeDescription_etale_cochain_complex_basic_properties_of_components

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.EtaleSimplicialChainsFreeDescription
namespace LateralTheory.Fin.EtaleSimplicialChainsFreeDescription
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleSimplicialChainsFreeDescription := etale_cochain_complex_basic_properties_of_components
end LateralTheory.Fin.EtaleSimplicialChainsFreeDescription
