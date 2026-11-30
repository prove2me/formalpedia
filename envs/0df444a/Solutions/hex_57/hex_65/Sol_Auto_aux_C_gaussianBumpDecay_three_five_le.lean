-- Prove2me | solution 1 for Auto.aux_C_gaussianBumpDecay_three_five_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:07:44.77299+00:00
-- url     : https://prove2.me/submissions/0efe134c-a4da-4a0b-bc15-7084fa1dc344

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_3b.hex_52.Thm_Auto_aux_rpow_twentyFour_five_halves_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    C_gaussianBumpDecay 3 5 ≤ 5690880 := by
  have hsqrt : Real.sqrt 152 ≤ 13 := by
    have hsquare : (Real.sqrt 152) ^ 2 = 152 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg (152 : ℝ)]
  have hpow : Real.rpow 152 (3 / 2 : ℝ) ≤ 1976 := by
    calc
      Real.rpow 152 (3 / 2 : ℝ) = Real.rpow 152 (1 / 2 + 1 : ℝ) := by
        congr 1
        norm_num
      _ = Real.rpow 152 (1 / 2 : ℝ) * (152 : ℝ) := by
        exact Real.rpow_add_one (by norm_num) _
      _ = Real.sqrt 152 * 152 := by
        rw [show Real.rpow 152 (1 / 2 : ℝ) = Real.sqrt 152 by
          exact (Real.sqrt_eq_rpow 152).symm]
      _ ≤ 13 * 152 := by gcongr
      _ = 1976 := by norm_num
  unfold C_gaussianBumpDecay
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one]
  change Real.rpow 152 (3 / 2 : ℝ) * Real.rpow 24 (5 / 2 : ℝ) ≤ 5690880
  calc
    Real.rpow 152 (3 / 2 : ℝ) * Real.rpow 24 (5 / 2 : ℝ) ≤ 1976 * 2880 := by
      exact mul_le_mul hpow aux_rpow_twentyFour_five_halves_le
        (Real.rpow_nonneg (by norm_num) _) (by norm_num)
    _ = 5690880 := by norm_num
end Auto
