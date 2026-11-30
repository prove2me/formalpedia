-- Prove2me | solution 1 for Hadamard.OrderOne.weierstrass_E_div_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:35:50.097338+00:00
-- url     : https://prove2.me/submissions/707a3543-336b-4306-8522-9b2ba19f6cc0

import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Definitions.hex_f3.hex_68.Def_Hadamard_OrderOne_MultipliableFactors
import Definitions.hex_2d.hex_14.Def_Hadamard_OrderOne_LocallyUniformProduct
import Definitions.hex_6f.hex_14.Def_Hadamard_OrderOne_LogDeriv
import Theorems.hex_7f.hex_64.Thm_Hadamard_weierstrass_E_ne_zero_general


set_option autoImplicit false
open Complex Filter
open scoped BigOperators
open Hadamard
open Hadamard.OrderOne
namespace Hadamard.OrderOne
theorem _root_.solution (p : ℕ) {a x : ℂ} (ha : a ≠ 0) (hx : x ≠ a) :
    weierstrass_E p (x / a) ≠ 0 := by
  refine weierstrass_E_ne_zero_general p (w := x / a) ?_
  intro hdiv
  have : x = a := (div_eq_one_iff_eq ha).1 hdiv
  exact hx this
end Hadamard.OrderOne
