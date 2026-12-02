-- Prove2me | solution 1 for UnitaryProducts.Corrector.centerCoeff_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:19:04.78884+00:00
-- url     : https://prove2.me/submissions/7a90b1c8-f58a-451d-811b-10351093668b

module
public import Mathlib
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Theorems.hex_3f.hex_5f.Thm_UnitaryProducts_Corrector_frameCoeff_even
public import Theorems.hex_aa.hex_b1.Thm_UnitaryProducts_Corrector_centerEvenCoeff_eq_frameEvenCoeff

set_option autoImplicit true
@[expose] public section
public section
open Real
open scoped BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
namespace UnitaryProducts.Corrector
theorem _root_.solution (k : ℕ) : centerCoeff (2 * k) = centerEvenCoeff k := by
  rw [centerCoeff, frameCoeff_even, centerEvenCoeff_eq_frameEvenCoeff]
end UnitaryProducts.Corrector
