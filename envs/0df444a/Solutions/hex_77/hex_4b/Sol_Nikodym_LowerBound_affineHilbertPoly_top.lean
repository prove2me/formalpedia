-- Prove2me | solution 1 for Nikodym.LowerBound.affineHilbertPoly_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:47:26.645268+00:00
-- url     : https://prove2.me/submissions/e9218784-fe09-48d8-a2e6-ceb77b409e33

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Theorems.hex_13.hex_94.Thm_Nikodym_LowerBound_affineHilbertPoly_eq
import Theorems.hex_cf.hex_52.Thm_Nikodym_LowerBound_hilbert_top


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution :
    affineHilbertPoly (⊤ : Ideal (MvPolynomial (Fin d) K)) = 0 :=
  affineHilbertPoly_eq _ <| Eventually.of_forall fun t ↦ by
    rw [hilbert_top, eval_zero, Nat.cast_zero]
end Nikodym.LowerBound
