-- Prove2me | solution 1 for Nikodym.LowerBound.EventuallyPoly.add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:16:59.495049+00:00
-- url     : https://prove2.me/submissions/2e257c97-6a0d-4ac5-9677-ebd8c04ca2a5

import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Theorems.hex_3b.hex_7b.Thm_Nikodym_LowerBound_LineIn_mono


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Polynomial Filter
open Nikodym.LowerBound.EventuallyPoly
namespace Nikodym.LowerBound.EventuallyPoly
theorem _root_.solution {f g : ℕ → ℚ} (hf : EventuallyPoly f) (hg : EventuallyPoly g) :
    EventuallyPoly (fun t ↦ f t + g t) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, (hp.and hq).mono fun t ht ↦ by
    change f t + g t = _
    rw [eval_add, ht.1, ht.2]⟩
end Nikodym.LowerBound.EventuallyPoly
