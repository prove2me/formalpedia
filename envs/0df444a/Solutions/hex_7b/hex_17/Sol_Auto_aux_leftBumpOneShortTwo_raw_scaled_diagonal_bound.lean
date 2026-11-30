-- Prove2me | solution 1 for Auto.aux_leftBumpOneShortTwo_raw_scaled_diagonal_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:46:00.833141+00:00
-- url     : https://prove2.me/submissions/6c479ab3-09d2-4309-988c-1b1b279e6f9d

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_d7.hex_bd.Thm_Auto_aux_leftBumpOneShortTwo_base_diagonal_deriv_bound
public import Theorems.hex_0e.hex_73.Thm_Auto_aux_leftBumpOneShortTwo_normalizer_dominates_diagonal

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
        (fun v : RealPlane => Real.rpow 2 ((k : ℝ) / 2) *
          integralFctKernel
            (fun y : ℝ => tBumpSchwartz (phiFourSchwartz b k) y)
            (WithLp.toLp 2 ![v.1, v.2]))
        (WithLp.toLp 2 ![x, -x])) z‖ ≤
      16 * C_leftBumpOneShortTwoAuxiliary ^ 2 * C_thetaTOffcenter := by
  let p : ℝ := Real.rpow 2 ((k : ℝ) / 2)
  have hp : 0 ≤ p := Real.rpow_nonneg (by norm_num) _
  have hple : p ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    have hkreal : (k : ℝ) ≤ -1 := by exact_mod_cast hk
    linarith
  have hbase := aux_leftBumpOneShortTwo_base_diagonal_deriv_bound b k hk m hm z
  have hformula :
      (fun x : ℝ => aux_planeFourier
        (fun v : RealPlane => p * integralFctKernel
          (fun y : ℝ => tBumpSchwartz (phiFourSchwartz b k) y)
          (WithLp.toLp 2 ![v.1, v.2]))
        (WithLp.toLp 2 ![x, -x])) =
      fun x => (p : ℂ) * aux_planeFourier
        (fun v : RealPlane => integralFctKernel
          (fun y : ℝ => tBumpSchwartz (phiFourSchwartz b k) y)
          (WithLp.toLp 2 ![v.1, v.2]))
        (WithLp.toLp 2 ![x, -x]) := by
    funext x
    rw [aux_leftBumpOneShort_planeFourier_const_mul]
  change ‖iteratedDeriv m
      (fun x : ℝ => aux_planeFourier
        (fun v : RealPlane => p * integralFctKernel
          (fun y : ℝ => tBumpSchwartz (phiFourSchwartz b k) y)
          (WithLp.toLp 2 ![v.1, v.2]))
        (WithLp.toLp 2 ![x, -x])) z‖ ≤ _
  rw [hformula, iteratedDeriv_const_mul_field, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
  calc
    p * ‖iteratedDeriv m
        (fun x : ℝ => aux_planeFourier
          (fun v : RealPlane => integralFctKernel
            (fun y : ℝ => tBumpSchwartz (phiFourSchwartz b k) y)
            (WithLp.toLp 2 ![v.1, v.2]))
          (WithLp.toLp 2 ![x, -x])) z‖ ≤
        p * (8 * (64 * ((2 : ℝ) ^ 14 * C_uniPair)) ^ 2) :=
      mul_le_mul_of_nonneg_left hbase hp
    _ ≤ 1 * (8 * (64 * ((2 : ℝ) ^ 14 * C_uniPair)) ^ 2) := by gcongr
    _ = 8 * (64 * ((2 : ℝ) ^ 14 * C_uniPair)) ^ 2 := by ring
    _ ≤ 16 * C_leftBumpOneShortTwoAuxiliary ^ 2 * C_thetaTOffcenter :=
      aux_leftBumpOneShortTwo_normalizer_dominates_diagonal
end Auto
