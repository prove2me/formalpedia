-- Prove2me | solution 1 for Formalism.ExponentWindows.E.PhiGammaCoboundaries.cob_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:32:39.080301+00:00
-- url     : https://prove2.me/submissions/d67aa8b4-731d-46b8-bb51-306f5a1a3839

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_01.hex_a8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_BaseGamC
import Theorems.hex_fa.hex_10.Thm_Formalism_ExponentWindows_E_PhiGammaCoboundaries_cob_add
import Theorems.hex_f8.hex_96.Thm_Formalism_ExponentWindows_E_PhiGammaCoboundaries_cob_neg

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
open Formalism.ExponentWindows.E.PhiGammaCoboundaries
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V]
namespace Formalism.ExponentWindows.E.PhiGammaCoboundaries
theorem _root_.solution (L : Lat B n V) {y z y' z' : ZMod n → V} (h : L.IsCobound y z)
    (h' : L.IsCobound y' z') : L.IsCobound (y - y') (z - z') := by
  simpa [sub_eq_add_neg] using cob_add L h (cob_neg L h')
end Formalism.ExponentWindows.E.PhiGammaCoboundaries
