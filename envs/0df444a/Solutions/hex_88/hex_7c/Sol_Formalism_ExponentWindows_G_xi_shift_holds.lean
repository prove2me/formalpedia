-- Prove2me | solution 1 for Formalism.ExponentWindows.G.xi_shift_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:22:05.233802+00:00
-- url     : https://prove2.me/submissions/47083b98-7791-47ba-9ef8-c6ea32b4d50f

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_6b.hex_a6.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_tp
import Theorems.hex_00.hex_f6.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_mem_Xi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
namespace Formalism.ExponentWindows.G
theorem _root_.solution : XiShift := by
  intro LL Ks D _ _ _ _ _ X g f
  simp only [mem_Xi, cf_tp]
  constructor
  · intro h i
    have := h (i + g)
    rwa [add_sub_cancel_right] at this
  · intro h i
    have := h (i - g)
    rwa [sub_add_cancel] at this
end Formalism.ExponentWindows.G
