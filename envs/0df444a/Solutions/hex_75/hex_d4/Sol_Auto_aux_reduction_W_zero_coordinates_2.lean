-- Prove2me | solution 2 for Auto.aux_reduction_W_zero_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:06:17.72948+00:00
-- url     : https://prove2.me/submissions/c3a7ca94-4a62-4a85-9350-c64eb2bc7bd5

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
