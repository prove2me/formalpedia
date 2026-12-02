-- Prove2me | solution 1 for UnitaryProducts.Corrector.summable_frameEvenCoeff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:03:03.389198+00:00
-- url     : https://prove2.me/submissions/94be3ecf-b7cb-476b-a9a9-b2a22c451b17

module
public import Mathlib
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions

set_option autoImplicit true
@[expose] public section
public section
open Real
open scoped BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
namespace UnitaryProducts.Corrector
theorem _root_.solution (k : ℕ) :
    Summable (fun m : ℕ ↦ 2 / (2 * π * (m + 1 : ℝ)) ^ (2 * k + 2)) := by
  have hs := (summable_pow_div_add (2 / (2 * π) ^ (2 * k + 2) : ℝ)
    (2 * k + 2) 1 (by omega)).of_norm
  simpa only [Nat.cast_one, mul_pow, div_div] using hs
end UnitaryProducts.Corrector
