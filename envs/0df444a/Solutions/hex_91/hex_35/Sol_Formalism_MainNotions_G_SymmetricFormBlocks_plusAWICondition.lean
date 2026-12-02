-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.plusAWICondition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:21:03.086872+00:00
-- url     : https://prove2.me/submissions/0cb35916-5db4-4bdb-beae-1d72b5d77230

import Definitions.hex_7a.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BePhiSmulRight
import Definitions.hex_e5.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PlusAWICondition
import Theorems.hex_4b.hex_55.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_plusAW_of_blockOK
import Theorems.hex_3c.hex_7f.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_gB_blockOK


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
theorem _root_.solution (CM : ℝ) : RestPlusAWI C0 CE1 CE2 X CM := by
  intro dl _ aTop _ x _
  exact plusAW_of_blockOK X.p (gB C0 CE1 CE2 X aTop 0 x.1) (gB_blockOK C0 CE1 CE2 X aTop 0 x.1) x.2.1 x.2.2 _
end Formalism.MainNotions.G.SymmetricFormBlocks
