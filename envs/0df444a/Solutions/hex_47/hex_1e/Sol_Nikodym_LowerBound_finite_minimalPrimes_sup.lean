-- Prove2me | solution 1 for Nikodym.LowerBound.finite_minimalPrimes_sup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:34:39.726129+00:00
-- url     : https://prove2.me/submissions/53f8bd4d-eb43-4990-bcb3-15d1023b273d

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K] {d : ℕ} (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
omit [I.IsPrime]
namespace Nikodym.LowerBound
theorem _root_.solution (g : MvPolynomial (Fin d) K) :
    (I ⊔ Ideal.span {g}).minimalPrimes.Finite :=
  Ideal.finite_minimalPrimes_of_isNoetherianRing _ _
end Nikodym.LowerBound
