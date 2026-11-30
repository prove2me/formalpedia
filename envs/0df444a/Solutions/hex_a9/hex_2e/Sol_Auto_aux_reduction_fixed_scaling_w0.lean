-- Prove2me | solution 1 for Auto.aux_reduction_fixed_scaling_w0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:30:37.958263+00:00
-- url     : https://prove2.me/submissions/863bf6b9-9812-4fcd-9e88-f9e7c348b2ec

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_a3.hex_3d.Thm_Auto_aux_reduction_fixed_scaling_down

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (s x : ℝ) (hs : 0 < s) :
    scaledBracketBumpReal (7 / 6 : ℝ) s x ≤
      2 * scaledBracketBumpReal (7 / 6 : ℝ) s (Real.sqrt 2 * x) := by
  have hsqrt : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have h := aux_reduction_fixed_scaling_down s (Real.sqrt 2 * x) hs
  have harg : (Real.sqrt 2 * x) / Real.sqrt 2 = x := by
    field_simp [hsqrt.ne']
  simpa [harg] using h
end Auto
