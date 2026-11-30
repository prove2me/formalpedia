-- Prove2me | solution 1 for Auto.aux_char_partial_sum_eq_rescaled
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:05:43.168724+00:00
-- url     : https://prove2.me/submissions/55347b95-ab61-48cc-8da9-5bdf94d31215

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_0d.hex_e7.Thm_Auto_aux_char_realRescaled_continuous
public import Theorems.hex_51.hex_8b.Thm_Auto_aux_char_convolution_integer_sum_eq
public import Theorems.hex_35.hex_2f.Thm_Auto_aux_char_convolution_sub_right

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) (N : ℕ)
    (hN : 1 ≤ N) :
    (fun x ↦
      aux_realConvolution (aux_indicator (Set.Icc 0 1)) (fun y ↦ b.phi0 y) x +
        aux_integerIntervalSum
          (fun ell ↦ aux_realConvolution (aux_indicator (Set.Icc 0 1))
            (aux_realRescaled ((2 : ℝ) ^ ell) (windowBasedBumpFunctions.theta b)))
          (-(N : ℤ)) (-1) x) =
      aux_realConvolution (aux_indicator (Set.Icc 0 1))
        (aux_realRescaled ((2 : ℝ) ^ (-(N : ℤ))) (fun y ↦ b.phi0 y)) := by
  have htheta : windowBasedBumpFunctions.theta b =
      aux_thetaBasic (fun y ↦ b.phi0 y) := by
    rfl
  have hphi : Continuous (fun y ↦ b.phi0 y) := b.phi0.continuous
  have hrescale : Continuous
      (aux_realRescaled ((2 : ℝ) ^ (-(N : ℤ))) (fun y ↦ b.phi0 y)) := by
    apply aux_char_realRescaled_continuous
    exact hphi
  have hone : (-(N : ℤ) + ((N - 1 : ℕ) : ℤ)) = -1 := by omega
  have hsum := aux_bumpBasic_partial_sum_eq (fun y ↦ b.phi0 y) (-(N : ℤ)) (N - 1)
  rw [hone] at hsum
  have hzeroScale : aux_realRescaled ((2 : ℝ) ^ ((-1 : ℤ) + 1))
      (fun y ↦ b.phi0 y) = fun y ↦ b.phi0 y := by
    funext y
    simp [aux_realRescaled]
  rw [hzeroScale] at hsum
  rw [aux_char_convolution_integer_sum_eq, htheta, hsum,
    aux_char_convolution_sub_right _ _ hrescale hphi]
  funext x
  simp
end Auto
