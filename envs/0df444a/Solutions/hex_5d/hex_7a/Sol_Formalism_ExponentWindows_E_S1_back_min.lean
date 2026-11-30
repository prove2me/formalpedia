-- Prove2me | solution 1 for Formalism.ExponentWindows.E.S1.back_min
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:36:15.877448+00:00
-- url     : https://prove2.me/submissions/85b9784d-213a-49e3-8652-a75e04644248

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel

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
theorem _root_.solution (i : ZMod n) {k : ℕ} (hk : k < back Cu i) : i - (k : ZMod n) ∉ Cu.cuts :=
  Nat.find_min (ex_back Cu i) hk
end Formalism.ExponentWindows.E.S1
