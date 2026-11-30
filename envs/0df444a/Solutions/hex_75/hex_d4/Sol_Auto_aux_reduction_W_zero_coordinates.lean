-- Prove2me | solution 1 for Auto.aux_reduction_W_zero_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:44:18.301572+00:00
-- url     : https://prove2.me/submissions/ce743b84-6edd-488c-ab68-9a779e744396

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (w₀ w₁ : ℝ) :
    W 0 (w₀ - w₁, w₀ + w₁) = (w₀ - w₁, w₀ + w₁) := by
  simp [W]
end Auto
