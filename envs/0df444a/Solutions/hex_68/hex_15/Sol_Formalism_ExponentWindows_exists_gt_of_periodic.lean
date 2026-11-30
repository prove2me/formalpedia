-- Prove2me | solution 1 for Formalism.ExponentWindows.exists_gt_of_periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:48:35.604945+00:00
-- url     : https://prove2.me/submissions/24832419-8417-4ea7-81fd-b736625eaec0

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_8c.hex_65.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_CutPlace
import Theorems.hex_9f.hex_12.Thm_Formalism_ExponentWindows_periodic_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows
variable {n j : ℕ} {A F : ℕ → Prop}
namespace Formalism.ExponentWindows
theorem _root_.solution (hn : 0 < n) (hF0 : F 0) (hFper : ∀ y, F (y + n) ↔ F y) (x : ℕ) :
    {y | x < y ∧ F y}.Nonempty := by
  refine ⟨(x + 1) * n, ?_, ?_⟩
  · nlinarith
  · have := (periodic_mul hFper 0 (x + 1)).mpr hF0
    simpa using this
end Formalism.ExponentWindows
