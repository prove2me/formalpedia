-- Prove2me | solution 1 for Formalism.ExponentWindows.E.S1.phiIter_lc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:39:38.233005+00:00
-- url     : https://prove2.me/submissions/46691027-4309-4681-a57f-3ef81d7fcde9

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel
import Theorems.hex_06.hex_5d.Thm_Formalism_ExponentWindows_E_S1_phi_lc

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
variable {O : Type} [CommRing O] (B : Base O)
namespace Formalism.ExponentWindows.E.S1
theorem _root_.solution (s k : ℕ) : (⇑B.φ)^[s] (B.lc ^ k) = B.lc ^ k :=
  Function.iterate_fixed (phi_lc B k) s
end Formalism.ExponentWindows.E.S1
