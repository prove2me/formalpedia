-- Prove2me | solution 1 for UnitaryProducts.Corrector.frameCoeff_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:07:41.363245+00:00
-- url     : https://prove2.me/submissions/b1313ede-12f2-4311-9dc0-52e947b7f02d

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
theorem _root_.solution (n : ℕ) : 0 ≤ frameCoeff n := by
  unfold frameCoeff frameEvenCoeff
  split_ifs
  · exact tsum_nonneg fun _ ↦ by positivity
  · exact le_rfl
end UnitaryProducts.Corrector
