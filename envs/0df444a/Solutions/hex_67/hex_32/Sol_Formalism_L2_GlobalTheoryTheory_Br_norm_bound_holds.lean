-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.norm_bound_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:53:05.81852+00:00
-- url     : https://prove2.me/submissions/6b5262c6-96b1-4e1c-8bc0-51bd60e60017

import Definitions.hex_cf.hex_2f.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormBoundOfInjectiveStable
import Definitions.hex_4c.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_SymmetricClausesOfFormsNorm
import Definitions.hex_ad.hex_36.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormBoundHolds
import Theorems.hex_40.hex_1f.Thm_Formalism_L2_GlobalTheoryTheory_Br_class_injective_holds
import Theorems.hex_53.hex_bf.Thm_Formalism_L2_GlobalTheoryTheory_Br_norm_bound_of_injective_stable
import Theorems.hex_62.hex_0a.Thm_Formalism_L2_GlobalTheoryTheory_Br_stabiliser_bijective_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution : NormBoundAtInfinity := norm_bound_of_injective_stable class_injective_holds stabiliser_bijective_holds
end Formalism.L2.GlobalTheoryTheory.Br
