-- Prove2me | solution 1 for Nikodym.LowerBound.evPoly_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:44:07.468133+00:00
-- url     : https://prove2.me/submissions/e2655bd6-cce6-4698-922b-ec121ceb743d

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Theorems.hex_fd.hex_71.Thm_Nikodym_LowerBound_eventuallyEq_nat_unique
import Theorems.hex_b5.hex_a7.Thm_Nikodym_LowerBound_evPoly_spec
import Theorems.hex_3b.hex_7b.Thm_Nikodym_LowerBound_LineIn_mono


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (h : ℕ → ℕ) {p : Polynomial ℚ}
    (hp : ∀ᶠ t : ℕ in atTop, (h t : ℚ) = p.eval (t : ℚ)) : evPoly h = p :=
  eventuallyEq_nat_unique <|
    ((evPoly_spec h ⟨p, hp⟩).and hp).mono fun _ ht ↦ ht.1.symm.trans ht.2
end Nikodym.LowerBound
