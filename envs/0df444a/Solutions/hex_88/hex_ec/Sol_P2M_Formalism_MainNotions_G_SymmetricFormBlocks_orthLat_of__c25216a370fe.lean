-- Prove2me | solution 1 for P2M_Formalism_MainNotions_G_SymmetricFormBlocks_orthLat_of__c25216a370fe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:25:40.800304+00:00
-- url     : https://prove2.me/submissions/3e7b94f8-c282-48e3-a4e4-1e59014c75e7

import Definitions.hex_86.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BePhiAddLeft
import Definitions.hex_07.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_OrthCountOf
import Theorems.hex_f5.hex_90.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_orthCount_of
import Theorems.hex_cb.hex_f0.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_orthLat_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (h1 : OrthBasisLat) (h2 : GoodLeSmall) : OrthLat := orthLat_of h1 (orthCount_of h2)
end Formalism.MainNotions.G.SymmetricFormBlocks
