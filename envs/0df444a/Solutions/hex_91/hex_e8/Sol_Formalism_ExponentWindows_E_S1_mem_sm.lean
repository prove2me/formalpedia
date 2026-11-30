-- Prove2me | solution 1 for Formalism.ExponentWindows.E.S1.mem_sm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:33:18.694858+00:00
-- url     : https://prove2.me/submissions/c4ebbdb9-5e2a-41e4-a44b-142657d3002e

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
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V]
namespace Formalism.ExponentWindows.E.S1
theorem _root_.solution {a : PowerSeries O} {S : Submodule (PowerSeries O) V} {v : V} :
    v ∈ sm a S ↔ ∃ u ∈ S, a • u = v := by
  simp [sm, Submodule.mem_map]
end Formalism.ExponentWindows.E.S1
