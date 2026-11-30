-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_raw_scaled_diagonal_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:41:27.51142+00:00
-- url     : https://prove2.me/submissions/e076d8b0-fd4b-492a-8110-ee703ae83a4a

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_a7.hex_34.Thm_Auto_aux_leftBumpOneShort_phiFour_base_diagonal_deriv_bound
public import Theorems.hex_b1.hex_7c.Thm_Auto_aux_leftBumpOneShort_normalizer_dominates_thetaTilde_pair
public import Theorems.hex_af.hex_bc.Thm_Auto_aux_leftBumpOneShort_rpow_zpow_product_le_one

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (b : windowBasedBumpFunctions) (k : ℤ) (hk : k ≤ -1)
    (m : ℕ) (hm : m < 3) (z : ℝ) :
    ‖iteratedDeriv m
      (fun x : ℝ => aux_planeFourier
        (fun v : RealPlane =>
          Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2) *
            integralFctKernel (fun y : ℝ => phiFourSchwartz b k y)
              (WithLp.toLp 2 ![v.1, v.2]))
        (WithLp.toLp 2 ![x, -x])) z‖ ≤
      aux_leftBumpOneShort_whitneyNormalizer := by
  let P : ℝ := Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2)
  let s : ℝ := (2 : ℝ) ^ (2 * k)
  let B : ℝ := 8 * ((2 : ℝ) ^ 14 * C_uniPair) ^ 2
  have hP : 0 ≤ P := Real.rpow_nonneg (by norm_num) _
  have hs : 0 ≤ s := (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hbase := aux_leftBumpOneShort_phiFour_base_diagonal_deriv_bound b k m hm z
  have hformula :
      (fun x : ℝ => aux_planeFourier
        (fun v : RealPlane => P *
          integralFctKernel (fun y : ℝ => phiFourSchwartz b k y)
            (WithLp.toLp 2 ![v.1, v.2]))
        (WithLp.toLp 2 ![x, -x])) =
      fun x => (P : ℂ) * aux_planeFourier
        (fun v : RealPlane =>
          integralFctKernel (fun y : ℝ => phiFourSchwartz b k y)
            (WithLp.toLp 2 ![v.1, v.2]))
        (WithLp.toLp 2 ![x, -x]) := by
    funext x
    rw [aux_leftBumpOneShort_planeFourier_const_mul]
  change ‖iteratedDeriv m
      (fun x : ℝ => aux_planeFourier
        (fun v : RealPlane => P *
          integralFctKernel (fun y : ℝ => phiFourSchwartz b k y)
            (WithLp.toLp 2 ![v.1, v.2]))
        (WithLp.toLp 2 ![x, -x])) z‖ ≤ _
  rw [hformula, iteratedDeriv_const_mul_field, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hP]
  have hbase' : ‖iteratedDeriv m
      (fun x : ℝ => aux_planeFourier
        (fun v : RealPlane =>
          integralFctKernel (fun y : ℝ => phiFourSchwartz b k y)
            (WithLp.toLp 2 ![v.1, v.2]))
        (WithLp.toLp 2 ![x, -x])) z‖ ≤ s * B := by
    simpa only [s, B] using hbase
  calc
    P * ‖iteratedDeriv m
        (fun x : ℝ => aux_planeFourier
          (fun v : RealPlane =>
            integralFctKernel (fun y : ℝ => phiFourSchwartz b k y)
              (WithLp.toLp 2 ![v.1, v.2]))
          (WithLp.toLp 2 ![x, -x])) z‖ ≤ P * (s * B) :=
      mul_le_mul_of_nonneg_left hbase' hP
    _ = (P * s) * B := by ring
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right
      (by simpa only [P, s] using
        aux_leftBumpOneShort_rpow_zpow_product_le_one k hk) hB
    _ = B := by ring
    _ ≤ aux_leftBumpOneShort_whitneyNormalizer :=
      aux_leftBumpOneShort_normalizer_dominates_thetaTilde_pair
end Auto
