-- Prove2me | solution 1 for Formalism.ExponentWindows.E.S1.back_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:12:39.353393+00:00
-- url     : https://prove2.me/submissions/f1e82f9e-b636-4a0b-9107-30a546c0ca82

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel
import Theorems.hex_f1.hex_b1.Thm_Formalism_ExponentWindows_E_S1_back_spec
import Theorems.hex_5d.hex_7a.Thm_Formalism_ExponentWindows_E_S1_back_min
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
theorem _root_.solution {i : ZMod n} (hi : i ∉ Cu.cuts) : back Cu i = back Cu (i - 1) + 1 := by
  apply back_eq
  · have := back_spec Cu (i - 1)
    have e : i - ((back Cu (i - 1) + 1 : ℕ) : ZMod n) = i - 1 - (back Cu (i - 1) : ZMod n) := by
      push_cast; ring
    rwa [e]
  · intro m hm
    rcases m with _ | m
    · simpa using hi
    · have := back_min Cu (i - 1) (k := m) (by omega)
      have e : i - ((m + 1 : ℕ) : ZMod n) = i - 1 - (m : ZMod n) := by push_cast; ring
      rwa [e]
end Formalism.ExponentWindows.E.S1
