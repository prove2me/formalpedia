-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.bsC_natCast_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:29:29.394066+00:00
-- url     : https://prove2.me/submissions/b528a097-4d2d-400f-a528-bec4cc4af823

import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
import Definitions.hex_44.hex_ca.Def_Formalism_SharpRestriction_InertJacobiLevels_LambdaRealEqShiftedWeight
import Definitions.hex_31.hex_01.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesAsm
import Theorems.hex_28.hex_59.Thm_Formalism_MainNotions_Inhab_bsC_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (N : ℕ) [NeZero N] (h t : ℕ) :
    (bsC (h : ZMod N) (t : ZMod N)).val = bsVal N (h % N) (t % N) := by
  rw [bsC_val, ZMod.val_natCast, ZMod.val_natCast]
end Formalism.MainNotions.Inhab
