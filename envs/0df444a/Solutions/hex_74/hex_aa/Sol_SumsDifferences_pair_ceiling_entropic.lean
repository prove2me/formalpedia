-- Prove2me | solution 1 for SumsDifferences.pair_ceiling_entropic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:25:01.034868+00:00
-- url     : https://prove2.me/submissions/82ccd0e5-3819-420e-aca8-638eba1c016c

module
public import Mathlib
public import Definitions.hex_ba.hex_62.Def_SumDifference_ThetaTwoCopyLemma
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
public import Definitions.hex_10.hex_d8.Def_SumDifference_ThetaClosedFormBound
public import Theorems.hex_54.hex_99.Thm_SumsDifferences_ClosedForm_card_sub_le_rpow_closed
public import Theorems.hex_15.hex_24.Thm_SumsDifferences_ClosedForm_lamInf_eq

set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
namespace SumsDifferences
theorem _root_.solution {G : Type*} [AddCommGroup G] [DecidableEq G] (X Y : Finset G) :
    (#(X - Y) : ℝ) ≤ (#(X + Y) : ℝ) ^ ((9451 * exp 1 - 3286) / (5378 * exp 1 + 787)) := by
  rw [← ClosedForm.lamInf_eq]
  exact ClosedForm.card_sub_le_rpow_closed X Y
end SumsDifferences
