-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.restDir_of_lvl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:30:56.682163+00:00
-- url     : https://prove2.me/submissions/6a4710c5-cfaf-48b5-a75e-cf34db7c65ed

import Definitions.hex_64.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SumFinrankLeOfIndep
import Definitions.hex_f4.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDirOfLvl
import Theorems.hex_f4.hex_41.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restDimBC_proved
import Theorems.hex_87.hex_be.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restDirQ_of
import Theorems.hex_e2.hex_9b.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restDir_of
import Theorems.hex_4f.hex_4b.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restSumSpan_proved


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
variable {C0 CE1 CE2 : ℝ} {X : Formalism.MainNotions.flipOneThree.Inst}
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (h : RestLvlDim C0 CE1 CE2 X) : RestDir C0 CE1 CE2 X :=
  restDir_of (restDirQ_of h (restSumSpan_proved C0 CE1 CE2 X)) (restDimBC_proved C0 CE1 CE2 X)
end Formalism.MainNotions.G.SymmetricFormBlocks
