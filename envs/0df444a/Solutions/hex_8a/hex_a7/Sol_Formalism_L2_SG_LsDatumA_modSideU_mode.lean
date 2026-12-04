-- Prove2me | solution 1 for Formalism.L2.SG.LsDatumA.modSideU_mode
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:07:49.634723+00:00
-- url     : https://prove2.me/submissions/0eec01ff-3cd1-4f45-970a-d6f2761d8261

import Definitions.hex_38.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ModSideUL
import Definitions.hex_eb.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GlobalCountOfModule
import Definitions.hex_e1.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GlobalCountOfSplitMode
import Theorems.hex_7b.hex_5e.Thm_Formalism_L2_SG_LsDatumA_modSideUL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LsDatumA
namespace Formalism.L2.SG.LsDatumA
theorem _root_.solution (hUG : ModSideUG) :
    Formalism.MainNotions.ThinScalesBound.AllLoc (fun M => ∀ r n : ℕ, ModSideU M r n M.split.isSome) := by
  intro F _ _ _ E _ _ _ _ M hM r n
  cases h : M.split.isSome
  · exact modSideUL F E M hM r n
  · exact hUG F E M hM r n
end Formalism.L2.SG.LsDatumA
