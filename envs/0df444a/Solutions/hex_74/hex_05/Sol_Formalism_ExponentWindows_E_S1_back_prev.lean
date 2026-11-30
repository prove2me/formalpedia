-- Prove2me | solution 1 for Formalism.ExponentWindows.E.S1.back_prev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:22:40.20985+00:00
-- url     : https://prove2.me/submissions/caa22226-71b7-45e7-aae6-57aa87a1f5f7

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
theorem _root_.solution {c : ZMod n} (hc : c ∈ Cu.cuts) : back Cu (c - 1) + 1 = Cu.ell c := by
  have h1 := Cu.ell_pos c hc
  obtain ⟨b, hb⟩ : ∃ b, Cu.ell c = b + 1 := ⟨Cu.ell c - 1, by omega⟩
  have : back Cu (c - 1) = b := by
    apply back_eq
    · have := Cu.prev_mem c hc
      rw [hb] at this
      have e : c - ((b + 1 : ℕ) : ZMod n) = c - 1 - (b : ZMod n) := by push_cast; ring
      rwa [e] at this
    · intro m hm
      have := Cu.no_inner c hc (m + 1) (by omega) (by omega)
      have e : c - ((m + 1 : ℕ) : ZMod n) = c - 1 - (m : ZMod n) := by push_cast; ring
      rwa [e] at this
  omega
end Formalism.ExponentWindows.E.S1
