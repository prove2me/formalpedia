-- Prove2me | solution 1 for Formalism.ExponentWindows.E.S1.phi_lc_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:39:43.431285+00:00
-- url     : https://prove2.me/submissions/03776d4b-5bb4-4aa1-aa04-7888d7f0159c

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
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V]
variable (L : Lat B n V)
namespace Formalism.ExponentWindows.E.S1
theorem _root_.solution (i : ZMod n) (s : ℕ) (v : V) :
    L.φ i (B.lc ^ s • v) = B.lc ^ s • L.φ i v := by
  rw [L.φ_semi, phi_lc]
end Formalism.ExponentWindows.E.S1
