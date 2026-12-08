-- Prove2me | solution 3 for Auto.aux_reduction_W_zero_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:34:18.868564+00:00
-- url     : https://prove2.me/submissions/4a2181d5-701a-480f-94f4-3fee1c254473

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
theorem solution (w₀ w₁ : ℝ) :
    W 0 (w₀ - w₁, w₀ + w₁) = (w₀ - w₁, w₀ + w₁) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
