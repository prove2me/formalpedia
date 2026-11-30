-- Prove2me | solution 1 for LateralTheory.Fin.EtaleSimplicialChainsFreeDescription.etale_cochain_complex_basic_properties_of_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:06:01.06782+00:00
-- url     : https://prove2.me/submissions/92d1e85e-d89c-4cf2-8265-e23d48d698b7

import Definitions.hex_0d.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialChainsBasicPropertiesHold
import Definitions.hex_11.hex_cb.Def_Development_EtaleCohomology_TateTwists_EtaleCochainComplexBasicPropertiesOfComponents
import Theorems.hex_72.hex_1c.Thm_LateralTheory_EtaleFoundations_etale_simplicial_chains_basic_properties_hold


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
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleSimplicialChainsFreeDescription := by
  apply LateralTheory.EtaleFoundations.etale_simplicial_chains_basic_properties_hold
end LateralTheory.Fin.EtaleSimplicialChainsFreeDescription
