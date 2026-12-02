-- Prove2me | solution 1 for UnitaryProducts.Corrector.summable_partialFraction_power
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:09:45.578994+00:00
-- url     : https://prove2.me/submissions/82670bf2-1008-4964-94d6-c6316aa36ace

module
public import Mathlib
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Theorems.hex_74.hex_8a.Thm_UnitaryProducts_Corrector_summable_frameEvenCoeff
public import Theorems.hex_fe.hex_0a.Thm_UnitaryProducts_Corrector_summable_frameEvenCoeff_power

set_option autoImplicit true
@[expose] public section
public section
open Real
open scoped BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
namespace UnitaryProducts.Corrector
theorem _root_.solution {x : ℝ} (hx : |x| < 2 * π) :
    Summable (fun p : ℕ × ℕ ↦
      2 / (2 * π * (p.2 + 1 : ℝ)) ^ (2 * p.1 + 2) * x ^ (2 * p.1)) := by
  apply (summable_prod_of_nonneg (f := fun p : ℕ × ℕ ↦
    2 / (2 * π * (p.2 + 1 : ℝ)) ^ (2 * p.1 + 2) * x ^ (2 * p.1))
    (fun p ↦ mul_nonneg (by positivity) ((even_two_mul p.1).pow_nonneg x))).mpr
  constructor
  · intro k
    exact (summable_frameEvenCoeff k).mul_right (x ^ (2 * k))
  apply (summable_frameEvenCoeff_power hx).congr
  intro k
  change frameEvenCoeff k * x ^ (2 * k) = _
  exact tsum_mul_right.symm
end UnitaryProducts.Corrector
