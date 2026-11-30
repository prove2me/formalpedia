-- Prove2me | solution 1 for Nikodym.LowerBound.affineHilbertPoly_bot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:40:52.798043+00:00
-- url     : https://prove2.me/submissions/6440379b-bfb4-4837-a0bd-bd7269485b84

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Theorems.hex_13.hex_94.Thm_Nikodym_LowerBound_affineHilbertPoly_eq
import Theorems.hex_d8.hex_4d.Thm_Nikodym_LowerBound_choosePoly_eval_natCast
import Theorems.hex_3b.hex_a4.Thm_Nikodym_LowerBound_hilbert_bot


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution :
    affineHilbertPoly (⊥ : Ideal (MvPolynomial (Fin d) K)) = choosePoly d :=
  affineHilbertPoly_eq _ <| Eventually.of_forall fun t ↦ by
    rw [hilbert_bot, choosePoly_eval_natCast]
end Nikodym.LowerBound
