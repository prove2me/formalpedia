-- Prove2me | solution 1 for Formalism.ExponentWindows.E.S1.back_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T20:56:04.206524+00:00
-- url     : https://prove2.me/submissions/c70d11a9-174b-438d-9d0c-addc8b1c2050

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel
import Theorems.hex_ef.hex_a4.Thm_Formalism_ExponentWindows_E_S1_back_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.S1
variable {n : ℕ} [NeZero n] (Cu : Cuts n)
namespace Formalism.ExponentWindows.E.S1
theorem _root_.solution {c : ZMod n} (hc : c ∈ Cu.cuts) : back Cu c = 0 :=
  back_eq Cu c 0 (by simpa using hc) (by simp)
end Formalism.ExponentWindows.E.S1
