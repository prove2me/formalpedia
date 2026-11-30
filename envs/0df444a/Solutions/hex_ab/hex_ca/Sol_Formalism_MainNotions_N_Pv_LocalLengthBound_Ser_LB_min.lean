-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.Ser.LB_min
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:49:56.149886+00:00
-- url     : https://prove2.me/submissions/d3800912-c9f2-45f8-b5e7-cbd69076e117

import Mathlib
import Definitions.hex_81.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSAddLeft
import Theorems.hex_51.hex_a5.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {LL : Type} [Field LL] {V : Type} [AddCommGroup V] [Module LL V]
namespace Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
theorem _root_.solution {m m' : ℤ} {f f' : ℤ → V} (hf : LB m f) (hf' : LB m' f') :
    LB (min m m') f ∧ LB (min m m') f' := by
  exact ⟨LB_mono hf (min_le_left _ _), LB_mono hf' (min_le_right _ _)⟩
end Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
