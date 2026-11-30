-- Prove2me | solution 1 for Nikodym.LowerBound.jetIdeal_eq_top_of_not_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:32:34.327939+00:00
-- url     : https://prove2.me/submissions/41f83504-233e-4654-a055-91282558c005

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Theorems.hex_97.hex_a4.Thm_Nikodym_LowerBound_sup_pointIdeal_eq_top_of_not_le

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K)) (x : Fin d → K) (r : ℕ)
namespace Nikodym.LowerBound
theorem _root_.solution {I : Ideal (MvPolynomial (Fin d) K)} {x : Fin d → K}
    (h : ¬ I ≤ pointIdeal x) (r : ℕ) : jetIdeal I x r = ⊤ :=
  Ideal.sup_pow_eq_top' (sup_pointIdeal_eq_top_of_not_le h)
end Nikodym.LowerBound
