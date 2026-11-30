-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.unit_lemma_case_a_unconditional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:16:14.274344+00:00
-- url     : https://prove2.me/submissions/fe1f94ad-4d05-4089-84e6-dfe9c1269b18

import Definitions.hex_da.hex_5b.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_SecondDescentFreePartHolds
import Definitions.hex_27.hex_00.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_TotallyRealRoots
import Theorems.hex_d6.hex_c2.Thm_Formalism_RepresentationBoundsCohomology_N2_unconditional_first_statement
import Theorems.hex_ad.hex_30.Thm_Formalism_RepresentationBoundsCohomology_N2_wA_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.N2
theorem _root_.solution : StatWA := wA_of unconditional_first_statement
end Formalism.RepresentationBoundsCohomology.N2
