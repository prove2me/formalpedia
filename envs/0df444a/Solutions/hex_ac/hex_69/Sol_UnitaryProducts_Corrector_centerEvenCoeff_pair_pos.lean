-- Prove2me | solution 1 for UnitaryProducts.Corrector.centerEvenCoeff_pair_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:08:01.556316+00:00
-- url     : https://prove2.me/submissions/e9a7a1aa-154a-4a8e-8624-a84ae78479ac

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
theorem _root_.solution (k m : ℕ) :
    0 < 2 / (2 * π * (2 * m + 1 : ℝ)) ^ (2 * k + 2) -
      2 / (2 * π * (2 * m + 2 : ℝ)) ^ (2 * k + 2) := by
  apply sub_pos.mpr
  apply div_lt_div_of_pos_left (by norm_num) (by positivity)
  apply pow_lt_pow_left₀ _ (by positivity) (by omega)
  gcongr
  linarith
end UnitaryProducts.Corrector
