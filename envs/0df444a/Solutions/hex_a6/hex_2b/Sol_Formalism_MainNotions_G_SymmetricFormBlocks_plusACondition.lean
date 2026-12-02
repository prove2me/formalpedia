-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.plusACondition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:25:36.226895+00:00
-- url     : https://prove2.me/submissions/50aa4c19-e6a2-465d-a3f8-7ad3a2638763

import Definitions.hex_7a.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BePhiSmulRight
import Definitions.hex_e5.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PlusAWICondition
import Theorems.hex_91.hex_35.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_plusAWICondition
import Theorems.hex_df.hex_3e.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restPlusA_of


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
open MvPolynomial Finset Formalism.GM.ProjS
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (CM : ℝ) : RestPlusA C0 CE1 CE2 X CM :=
  restPlusA_of C0 CE1 CE2 X CM (plusAWICondition C0 CE1 CE2 X CM)
end Formalism.MainNotions.G.SymmetricFormBlocks
