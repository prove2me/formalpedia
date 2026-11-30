-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.Ser.LB_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:19:47.039333+00:00
-- url     : https://prove2.me/submissions/93710727-0f6c-488f-b72c-968b16979577

import Mathlib
import Definitions.hex_81.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSAddLeft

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
theorem _root_.solution {m : ℤ} {f f' : ℤ → V} (hf : LB m f) (hf' : LB m f') : LB m (f - f') := by
  intro k hk
  simp [hf k hk, hf' k hk]
end Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
