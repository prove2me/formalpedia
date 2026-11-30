-- Prove2me | solution 1 for Auto.aux_char_convolution_integer_sum_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:46:53.112062+00:00
-- url     : https://prove2.me/submissions/0611b9a5-66f7-4a1c-aede-b524077eaf02

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_0d.hex_e7.Thm_Auto_aux_char_realRescaled_continuous
public import Theorems.hex_3a.hex_66.Thm_Auto_aux_char_indicator_mul_integrable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions)
    (a c : ℤ) :
    aux_integerIntervalSum
      (fun ell ↦ aux_realConvolution (aux_indicator (Set.Icc 0 1))
        (aux_realRescaled ((2 : ℝ) ^ ell) (windowBasedBumpFunctions.theta b))) a c =
      aux_realConvolution (aux_indicator (Set.Icc 0 1))
        (aux_integerIntervalSum
          (fun ell ↦ aux_realRescaled ((2 : ℝ) ^ ell)
            (windowBasedBumpFunctions.theta b)) a c) := by
  funext x
  have htheta : Continuous (windowBasedBumpFunctions.theta b) := by
    unfold windowBasedBumpFunctions.theta
    apply b.phi0.continuous.sub
    apply aux_char_realRescaled_continuous 2
    exact b.phi0.continuous
  have hscale (ell : ℤ) : Continuous
      (aux_realRescaled ((2 : ℝ) ^ ell) (windowBasedBumpFunctions.theta b)) := by
    apply aux_char_realRescaled_continuous
    exact htheta
  unfold aux_integerIntervalSum aux_realConvolution
  change (∑ j ∈ Finset.Icc a c,
      ∫ y : ℝ, aux_indicator (Set.Icc 0 1) y *
        aux_realRescaled ((2 : ℝ) ^ j) (windowBasedBumpFunctions.theta b) (x - y)) =
      ∫ y : ℝ, aux_indicator (Set.Icc 0 1) y *
        ∑ j ∈ Finset.Icc a c,
          aux_realRescaled ((2 : ℝ) ^ j) (windowBasedBumpFunctions.theta b) (x - y)
  rw [show (fun y : ℝ => aux_indicator (Set.Icc 0 1) y *
      ∑ j ∈ Finset.Icc a c,
        aux_realRescaled ((2 : ℝ) ^ j) (windowBasedBumpFunctions.theta b) (x - y)) =
      fun y : ℝ => ∑ j ∈ Finset.Icc a c,
        aux_indicator (Set.Icc 0 1) y *
          aux_realRescaled ((2 : ℝ) ^ j) (windowBasedBumpFunctions.theta b) (x - y) by
        funext y
        rw [Finset.mul_sum]]
  rw [MeasureTheory.integral_finsetSum]
  intro ell _
  exact aux_char_indicator_mul_integrable _ (hscale ell) x
end Auto
