-- Prove2me | solution 1 for Auto.aux_phiThreeBC.B_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:10:49.245793+00:00
-- url     : https://prove2.me/submissions/449ba769-a83f-47d1-ba82-4a594f0a77c3

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_3b.hex_d8.Thm_Auto_aux_phiThreeBC_F_contDiff
public import Theorems.hex_90.hex_d3.Thm_Auto_aux_phiThreeBC_F_deriv_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
open Auto.aux_phiThreeBC
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal
namespace Auto.aux_phiThreeBC
theorem _root_.solution (b : windowBasedBumpFunctions) (m : ℕ)
    (hm : m ≤ 3) (k : ℤ) (hk : -2 ≤ k) (x : ℝ) :
    ‖iteratedDeriv m (B b k) x‖ ≤ (4 : ℝ) ^ m * C_uniPair := by
  have hF : ContDiff ℝ m (F b) :=
    (F_contDiff b).of_le (show (m : WithTop ℕ∞) ≤ 3 by exact_mod_cast hm)
  rw [show B b k = fun x => F b ((2 : ℝ) ^ (-k) * x) by rfl,
    congrFun (iteratedDeriv_comp_const_smul hF ((2 : ℝ) ^ (-k))) x,
    norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (zpow_nonneg (by norm_num) _) _)]
  have hscale : (2 : ℝ) ^ (-k) ≤ 4 := by
    have hneg : -k ≤ 2 := by omega
    calc
      (2 : ℝ) ^ (-k) ≤ (2 : ℝ) ^ (2 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) hneg
      _ = 4 := by norm_num
  have hpow : ((2 : ℝ) ^ (-k)) ^ m ≤ (4 : ℝ) ^ m :=
    pow_le_pow_left₀ (zpow_nonneg (by norm_num) _) hscale m
  have hderiv := F_deriv_bound b m hm ((2 : ℝ) ^ (-k) * x)
  calc
    ((2 : ℝ) ^ (-k)) ^ m *
        ‖iteratedDeriv m (F b) ((2 : ℝ) ^ (-k) * x)‖ ≤
        (4 : ℝ) ^ m * C_uniPair := by
          calc
            ((2 : ℝ) ^ (-k)) ^ m *
                ‖iteratedDeriv m (F b) ((2 : ℝ) ^ (-k) * x)‖ ≤
                (4 : ℝ) ^ m *
                  ‖iteratedDeriv m (F b) ((2 : ℝ) ^ (-k) * x)‖ :=
              mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
            _ ≤ (4 : ℝ) ^ m * C_uniPair :=
              mul_le_mul_of_nonneg_left hderiv (pow_nonneg (by norm_num) _)
end Auto.aux_phiThreeBC
