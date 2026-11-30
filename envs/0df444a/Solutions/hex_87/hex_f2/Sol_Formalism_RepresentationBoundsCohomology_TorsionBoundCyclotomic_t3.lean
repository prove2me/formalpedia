-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.t3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T18:02:20.355669+00:00
-- url     : https://prove2.me/submissions/a4a468bd-301c-43f9-9ab3-82c6008376a1

import Definitions.hex_36.hex_d0.Def_Formalism_WachLatticeTwists_HodgeTateChains_Statement
import Definitions.hex_ea.hex_af.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_Complete
import Theorems.hex_b8.hex_c6.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_onePlus
import Theorems.hex_e4.hex_d0.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_third_estimate_of_first_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : PerturbationOperatorIntegral := third_estimate_of_first_two onePlus
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
