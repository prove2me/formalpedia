-- Prove2me | solution 1 for Formalism.ExponentWindows.filt_eq_of_no_jump_between
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:41:39.692251+00:00
-- url     : https://prove2.me/submissions/efadf43e-7e83-4950-bd7e-ad674dc48e5b

import Mathlib
import Definitions.hex_df.hex_09.Def_Formalism_DistinguishedUnitIdeals_UnivPart
import Definitions.hex_cb.hex_8b.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Rounding
import Theorems.hex_a4.hex_39.Thm_Formalism_ExponentWindows_filt_eq_of_no_jump

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows
variable {K D : Type} [Field K] [AddCommGroup D] [Module K D]
namespace Formalism.ExponentWindows
theorem _root_.solution (Fil : ℤ → Submodule K D) (a c : ℤ)
    (h : ∀ u, a ≤ u → u < c → Fil u = Fil (u+1)) : ∀ u, a ≤ u → u ≤ c → Fil u = Fil c := by
  intro u hu huc
  exact filt_eq_of_no_jump Fil u c huc (fun v h1 h2 => h v (by omega) h2)
end Formalism.ExponentWindows
