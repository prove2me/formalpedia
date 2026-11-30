-- Prove2me | solution 1 for Auto.aux_mainBumpTwo_psi_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:36:46.504466+00:00
-- url     : https://prove2.me/submissions/03539c5b-78c8-4c03-838a-7f40fdc6a8ae

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_48.hex_ff.Thm_Auto_aux_mainBumpOne_T_cast_eq
public import Theorems.hex_25.hex_15.Thm_Auto_aux_mainBumpTwo_phiThree_fourier_support
public import Theorems.hex_cd.hex_d2.Thm_Auto_aux_mainBumpTwo_phiThree_deriv_bound
public import Theorems.hex_7c.hex_39.Thm_Auto_aux_mainBumpTwo_phiThree_T_deriv_bound
public import Theorems.hex_e7.hex_70.Thm_Auto_aux_mainBumpTwo_C_absDerivFourierTPhiThreeLe_two_pos
public import Theorems.hex_8a.hex_b6.Thm_Auto_aux_mainBumpTwo_psi_fourier
public import Theorems.hex_db.hex_33.Thm_Auto_aux_mainBumpTwo_psi_T_fourier

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions)
    (k : ℤ) : aux_mainAuxiliaryTwoHypotheses (aux_mainBumpTwo_psi b k) := by
  let c : ℝ := C_absDerivFourierTPhiThreeLe 2
  have hc : 0 < c := by
    exact aux_mainBumpTwo_C_absDerivFourierTPhiThreeLe_two_pos
  constructor
  · constructor
    · intro xi hxi
      have hne := Function.mem_support.mp hxi
      rw [aux_mainBumpTwo_psi_fourier] at hne
      have hrawne : FourierTransform.fourier
          (fun x : ℝ ↦ (windowBasedBumpFunctions.phiThree b k x : ℂ)) xi ≠ 0 :=
        (mul_ne_zero_iff.mp hne).2
      exact aux_mainBumpTwo_phiThree_fourier_support b k
        (Function.mem_support.mpr hrawne)
    · intro m hm xi
      change ‖iteratedDeriv m
        (fun z : ℝ => FourierTransform.fourier
          (fun x : ℝ ↦ (aux_mainBumpTwo_psi b k x : ℂ)) z) xi‖ ≤ 1
      have hformula :
          (fun z : ℝ => FourierTransform.fourier
            (fun x : ℝ ↦ (aux_mainBumpTwo_psi b k x : ℂ)) z) =
            fun z => ((c⁻¹ : ℝ) : ℂ) * FourierTransform.fourier
              (fun x : ℝ ↦ (windowBasedBumpFunctions.phiThree b k x : ℂ)) z := by
        funext z
        simpa [c] using aux_mainBumpTwo_psi_fourier b k z
      rw [hformula, iteratedDeriv_const_mul_field]
      have hraw := aux_mainBumpTwo_phiThree_deriv_bound b k m hm xi
      change ‖((c⁻¹ : ℝ) : ℂ) * iteratedDeriv m
        (FourierTransform.fourier
          (fun x : ℝ ↦ (windowBasedBumpFunctions.phiThree b k x : ℂ))) xi‖ ≤ 1
      calc
        ‖((c⁻¹ : ℝ) : ℂ) * iteratedDeriv m
            (FourierTransform.fourier
              (fun x : ℝ ↦ (windowBasedBumpFunctions.phiThree b k x : ℂ))) xi‖ =
            c⁻¹ * ‖iteratedDeriv m
              (FourierTransform.fourier
                (fun x : ℝ ↦ (windowBasedBumpFunctions.phiThree b k x : ℂ))) xi‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (inv_pos.mpr hc)]
        _ ≤ c⁻¹ * c := by
              exact mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr hc.le)
        _ = 1 := by field_simp [hc.ne']
  · intro m hm xi
    have hsmooth : ContDiff ℝ 1 (fun y : ℝ => aux_mainBumpTwo_psi b k y) :=
      (aux_mainBumpTwo_psi b k).smooth 1
    rw [← aux_mainBumpOne_T_cast_eq _ hsmooth]
    change ‖iteratedDeriv m
      (fun z : ℝ => FourierTransform.fourier (fun x : ℝ ↦
        (Auto.aux_sd_T
          (fun y ↦ aux_mainBumpTwo_psi b k y) x : ℂ)) z) xi‖ ≤ 1
    have hformula :
        (fun z : ℝ => FourierTransform.fourier (fun x : ℝ ↦
          (Auto.aux_sd_T
            (fun y ↦ aux_mainBumpTwo_psi b k y) x : ℂ)) z) =
          fun z => ((c⁻¹ : ℝ) : ℂ) * FourierTransform.fourier (fun x : ℝ ↦
            (Auto.aux_sd_T
              (windowBasedBumpFunctions.phiThree b k) x : ℂ)) z := by
      funext z
      simpa [c] using aux_mainBumpTwo_psi_T_fourier b k z
    rw [hformula, iteratedDeriv_const_mul_field]
    have hraw := aux_mainBumpTwo_phiThree_T_deriv_bound b k m hm xi
    change ‖((c⁻¹ : ℝ) : ℂ) * iteratedDeriv m
      (FourierTransform.fourier (fun x : ℝ ↦
        (Auto.aux_sd_T
          (windowBasedBumpFunctions.phiThree b k) x : ℂ))) xi‖ ≤ 1
    calc
      ‖((c⁻¹ : ℝ) : ℂ) * iteratedDeriv m
          (FourierTransform.fourier (fun x : ℝ ↦
            (Auto.aux_sd_T
              (windowBasedBumpFunctions.phiThree b k) x : ℂ))) xi‖ =
          c⁻¹ * ‖iteratedDeriv m
            (FourierTransform.fourier (fun x : ℝ ↦
              (Auto.aux_sd_T
                (windowBasedBumpFunctions.phiThree b k) x : ℂ))) xi‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hc)]
      _ ≤ c⁻¹ * c := by
            exact mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr hc.le)
      _ = 1 := by field_simp [hc.ne']
end Auto
