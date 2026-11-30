-- Prove2me | solution 1 for Auto.absDerivFourierTPhiThreeLe
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:16:08.286888+00:00
-- url     : https://prove2.me/submissions/cd7b873d-f510-4d85-b476-3bdcb49d1c52

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_44.hex_5b.Thm_Auto_absDerivFourierPhiThreeLe
public import Theorems.hex_92.hex_e0.Thm_Auto_aux_TphiThree_aux_T_cast_eq
public import Theorems.hex_af.hex_5f.Thm_Auto_fourierDerivativeMul


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) (m : ℕ)
    (hm : m < 3) (k : ℤ) (ξ : ℝ) (hξ : |ξ| ≤ 1) :
    ‖iteratedDeriv m
      (FourierTransform.fourier
        (fun x : ℝ ↦ (aux_sd_T (windowBasedBumpFunctions.phiThree b k) x : ℂ))) ξ‖ ≤
      C_absDerivFourierTPhiThreeLe m := by
  rcases aux_TphiThree_phiThree_schwartz b k with ⟨Phi, hPhi⟩
  have hphi_fun : (fun x : ℝ ↦ (windowBasedBumpFunctions.phiThree b k x : ℂ)) = Phi := by
    funext x
    exact (hPhi x).symm
  have hreal : (fun x : ℝ => windowBasedBumpFunctions.phiThree b k x) =
      fun x : ℝ => (Phi x).re := by
    funext x
    rw [hPhi]
    simp
  have hsmooth : ContDiff ℝ 1 (windowBasedBumpFunctions.phiThree b k) := by
    change ContDiff ℝ 1 (fun x : ℝ => windowBasedBumpFunctions.phiThree b k x)
    rw [hreal]
    exact Complex.reCLM.contDiff.comp (Phi.smooth 1)
  have hT : (fun x : ℝ ↦ (aux_sd_T (windowBasedBumpFunctions.phiThree b k) x : ℂ)) =
      Auto.aux_T (fun x : ℝ ↦ Phi x) := by
    rw [aux_TphiThree_aux_T_cast_eq _ hsmooth, hphi_fun]
  rw [hT, Auto.fourierDerivativeMul]
  have hm1 : m + 1 < 4 := by omega
  have h0 := absDerivFourierPhiThreeLe b m (by omega) k ξ hξ
  have h1 := absDerivFourierPhiThreeLe b (m + 1) hm1 k ξ hξ
  rw [hphi_fun] at h0 h1
  rw [norm_neg]
  calc
    ‖(m : ℂ) * iteratedDeriv m (FourierTransform.fourier (Phi : ℝ → ℂ)) ξ +
        (ξ : ℂ) * iteratedDeriv (m + 1)
          (FourierTransform.fourier (Phi : ℝ → ℂ)) ξ‖ ≤
        ‖(m : ℂ) * iteratedDeriv m (FourierTransform.fourier (Phi : ℝ → ℂ)) ξ‖ +
          ‖(ξ : ℂ) * iteratedDeriv (m + 1)
            (FourierTransform.fourier (Phi : ℝ → ℂ)) ξ‖ := norm_add_le _ _
    _ = (m : ℝ) * ‖iteratedDeriv m (FourierTransform.fourier (Phi : ℝ → ℂ)) ξ‖ +
          |ξ| * ‖iteratedDeriv (m + 1)
            (FourierTransform.fourier (Phi : ℝ → ℂ)) ξ‖ := by
          rw [norm_mul, norm_mul, norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ m * C_absDerivFourierPhiThreeLe m +
          C_absDerivFourierPhiThreeLe (m + 1) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left h0 (by positivity)
          · calc
              |ξ| * ‖iteratedDeriv (m + 1)
                  (FourierTransform.fourier (Phi : ℝ → ℂ)) ξ‖ ≤
                  1 * ‖iteratedDeriv (m + 1)
                    (FourierTransform.fourier (Phi : ℝ → ℂ)) ξ‖ := by
                    gcongr
              _ ≤ C_absDerivFourierPhiThreeLe (m + 1) := by simpa using h1
    _ = C_absDerivFourierTPhiThreeLe m := by
      rw [C_absDerivFourierTPhiThreeLe]
end Auto
