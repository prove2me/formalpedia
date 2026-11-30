-- Prove2me | solution 1 for Formalism.ExponentWindows.E.S1.gam_lc_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:53:18.018563+00:00
-- url     : https://prove2.me/submissions/2b454bcd-d241-425b-bdf6-63e495c76100

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel
import Theorems.hex_f8.hex_9f.Thm_Formalism_ExponentWindows_E_S1_gam_lc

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
    L.γ i (B.lc ^ s • v) = B.lc ^ s • L.γ i v := by
  rw [L.γ_semi, gam_lc]
end Formalism.ExponentWindows.E.S1
