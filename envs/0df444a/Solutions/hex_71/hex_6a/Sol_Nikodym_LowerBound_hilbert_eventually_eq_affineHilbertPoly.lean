-- Prove2me | solution 1 for Nikodym.LowerBound.hilbert_eventually_eq_affineHilbertPoly
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:07:15.023791+00:00
-- url     : https://prove2.me/submissions/b48f4e87-945d-4eb6-a764-7f24bc0d77a9

import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Theorems.hex_82.hex_b8.Thm_Nikodym_LowerBound_hilbert_eventually_polynomial
import Theorems.hex_f3.hex_e6.Thm_Nikodym_LowerBound_affineHilbertPoly_spec


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Polynomial Filter
variable {N : ℕ}
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) :
    ∀ᶠ t : ℕ in atTop, (hilbert I t : ℚ) = (affineHilbertPoly I).eval (t : ℚ) :=
  affineHilbertPoly_spec I (hilbert_eventually_polynomial I)
end Nikodym.LowerBound
