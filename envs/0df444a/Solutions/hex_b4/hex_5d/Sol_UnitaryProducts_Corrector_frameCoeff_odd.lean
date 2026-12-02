-- Prove2me | solution 1 for UnitaryProducts.Corrector.frameCoeff_odd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:03:04.720672+00:00
-- url     : https://prove2.me/submissions/37ea5d4b-2834-454f-9a50-6061a9dc3db6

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
theorem _root_.solution (k : ℕ) : frameCoeff (2 * k + 1) = 0 := by
  simp [frameCoeff]
end UnitaryProducts.Corrector
