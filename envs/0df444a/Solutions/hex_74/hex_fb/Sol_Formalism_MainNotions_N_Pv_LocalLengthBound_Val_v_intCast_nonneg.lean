-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.Val.v_intCast_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:22:39.177643+00:00
-- url     : https://prove2.me/submissions/8d948dcd-fa15-4b5c-97bc-682433c110a5

import Mathlib
import Definitions.hex_85.hex_92.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ZpowNeOneOfClose
import Theorems.hex_9c.hex_50.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Val_v_natCast_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.Val
variable {LL : Type} [Field LL] (v : AddValuation LL (WithTop ℚ))
namespace Formalism.MainNotions.N.Pv.LocalLengthBound.Val
theorem _root_.solution (z : ℤ) : 0 ≤ v (z : LL) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · first
    | (rw [Int.cast_natCast]; exact v_natCast_nonneg v n)
    | (simp only [Int.cast_natCast]; exact v_natCast_nonneg v n)
    | (push_cast; exact v_natCast_nonneg v n)
  · first
    | (rw [Int.cast_neg, Int.cast_natCast, v.map_neg]; exact v_natCast_nonneg v n)
    | (push_cast; rw [v.map_neg]; exact v_natCast_nonneg v n)
end Formalism.MainNotions.N.Pv.LocalLengthBound.Val
