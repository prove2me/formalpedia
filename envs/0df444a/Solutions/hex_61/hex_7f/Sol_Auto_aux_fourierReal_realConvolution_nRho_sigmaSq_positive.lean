-- Prove2me | solution 1 for Auto.aux_fourierReal_realConvolution_nRho_sigmaSq_positive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:05:10.242332+00:00
-- url     : https://prove2.me/submissions/70a0ad2b-a5d0-439f-ad3f-9b74fa60f93c

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_6d.hex_59.Thm_Auto_sigmaMultiplier_memW0
public import Theorems.hex_27.hex_d2.Thm_Auto_nMultiplierRho_memW0
public import Theorems.hex_9f.hex_54.Thm_Auto_aux_fourierReal_nMultiplierRho_positive
public import Theorems.hex_6a.hex_d1.Thm_Auto_aux_fourierReal_realConvolution
public import Theorems.hex_65.hex_2a.Thm_Auto_aux_fourScaleFrequency_mul_sqrt_sq_eq_phiDifference
public import Theorems.hex_b6.hex_5c.Thm_Auto_aux_fourierReal_sigmaMultiplier_positive
public import Theorems.hex_ab.hex_8c.Thm_Auto_aux_realConvolution_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    {n : ℕ} (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ)
    (hzero : ι.1.1 ≠ 0) (hpositive : 0 < ι.1.1)
    (hk : ¬ γ.k < n - 1) (u : ℝ) :
    aux_fourierReal
      (realConvolution (nMultiplierRho γ hkn ι i j)
        (realConvolution (sigmaMultiplier γ ι i j) (sigmaMultiplier γ ι i j))) u =
      FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))
          (((2 : ℝ) ^ (ι.1.1 - 1) * γ.scales i 1
            (j + (geometricDelta γ : ℤ))) * u) -
        FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))
          (((2 : ℝ) ^ ι.1.1 * γ.scales i 1
            (j + (geometricDelta γ : ℤ))) * u) := by
  let r : ℤ := j + (geometricDelta γ : ℤ)
  let p : ℝ := (2 : ℝ) ^ ι.1.1
  have hp : 0 < p := zpow_pos (by norm_num) _
  have hmuMinus : 0 < p * γ.scales i 1 (r - 1) :=
    mul_pos hp (γ.scales_spaced i 1 _).1
  have hmuScale : 2 * (p * γ.scales i 1 (r - 1)) ≤ p * γ.scales i 1 r := by
    calc
      2 * (p * γ.scales i 1 (r - 1)) = p * (2 * γ.scales i 1 (r - 1)) := by ring
      _ ≤ p * γ.scales i 1 r := mul_le_mul_of_nonneg_left
        (by simpa only [sub_add_cancel] using (γ.scales_spaced i 1 (r - 1)).2) hp.le
  rw [aux_fourierReal_realConvolution _ _
    (nMultiplierRho_memW0 γ hkn ι i j)
    (aux_realConvolution_memW0 _ _ (sigmaMultiplier_memW0 γ ι i j)
      (sigmaMultiplier_memW0 γ ι i j)) u,
    aux_fourierReal_realConvolution _ _
      (sigmaMultiplier_memW0 γ ι i j) (sigmaMultiplier_memW0 γ ι i j) u,
    aux_fourierReal_nMultiplierRho_positive γ hkn ι i j hzero hpositive u,
    aux_fourierReal_sigmaMultiplier_positive γ ι i j hzero hpositive u,
    nMultiplierFourScaleExponent, if_neg hk]
  dsimp [r, p] at hmuMinus hmuScale ⊢
  rw [← mul_assoc]
  exact aux_fourScaleFrequency_mul_sqrt_sq_eq_phiDifference _ _ _ _ _ _ hmuMinus hmuScale
end Auto
