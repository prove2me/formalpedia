-- Prove2me | solution 1 for Nikodym.LowerBound.evPoly_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:47:00.335213+00:00
-- url     : https://prove2.me/submissions/32a7048e-838c-4152-897e-6056b26c19fd

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (h : ℕ → ℕ)
    (hp : ∃ p : Polynomial ℚ, ∀ᶠ t : ℕ in atTop, (h t : ℚ) = p.eval (t : ℚ)) :
    ∀ᶠ t : ℕ in atTop, (h t : ℚ) = (evPoly h).eval (t : ℚ) := by
  classical
  rw [evPoly, dif_pos hp]
  exact hp.choose_spec
end Nikodym.LowerBound
