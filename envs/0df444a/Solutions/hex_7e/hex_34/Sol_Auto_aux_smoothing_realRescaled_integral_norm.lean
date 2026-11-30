-- Prove2me | solution 1 for Auto.aux_smoothing_realRescaled_integral_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:23:30.708136+00:00
-- url     : https://prove2.me/submissions/044fe648-d0c2-4b73-b93c-9ab53e1edb40

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (psi : ℝ → ℝ) (t : ℝ)
    (ht : 0 < t) :
    (∫ x : ℝ, ‖aux_realRescaled t psi x‖) = ∫ x : ℝ, ‖psi x‖ := by
  unfold aux_realRescaled
  rw [show (fun x : ℝ => ‖t⁻¹ * psi (t⁻¹ * x)‖) =
      fun x => t⁻¹ * ‖psi (t⁻¹ * x)‖ by
        funext x
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)],
    integral_const_mul,
    Measure.integral_comp_inv_mul_left (fun x : ℝ => ‖psi x‖) t,
    abs_of_pos ht, smul_eq_mul]
  field_simp
end Auto
