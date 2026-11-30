-- Prove2me | solution 1 for Auto.aux_caseTwo.scratch_nMultiplierRho_negative_integral_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:54:36.589329+00:00
-- url     : https://prove2.me/submissions/2adab94f-a655-4abf-ab73-83c42cd8936e

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_f6.hex_5d.Thm_Auto_aux_gaussianBumpDecomposition_phiHat_continuous
public import Theorems.hex_e6.hex_2e.Thm_Auto_aux_gaussianBumpDecomposition_rhoFrequency_compactSupport
public import Theorems.hex_7d.hex_c1.Thm_Auto_aux_gaussianBumpDecomposition_rhoFrequency_continuous
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_c0.hex_ef.Thm_Auto_aux_standardBumpComplex_memW0
public import Theorems.hex_f7.hex_22.Thm_Auto_nMultiplierRhoComplex_memW0
public import Theorems.hex_17.hex_4a.Thm_Auto_standardBumpProperties_fourierShape


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
namespace Auto.aux_caseTwo
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (hzero : ι.1.1 ≠ 0) (hnegative : ι.1.1 < 0) :
    (∫ x : ℝ, nMultiplierRho γ hkn ι i j x) = 0 := by
  let r : ℤ := j - (geometricDelta γ : ℤ) - 1
  let h : ℤ := ι.1.1
  let a : ℤ → ℝ := γ.scales i 1
  let muMinus : ℝ := (2 : ℝ) ^ h * a r
  let muPlus : ℝ := (2 : ℝ) ^ h * a (r + 1)
  let lamMinus : ℝ := (2 : ℝ) ^ h * a r
  let lamPlus : ℝ := (2 : ℝ) ^ (h + 1) * a r
  let phiHat : ℝ → ℂ := FourierTransform.fourier (fun z : ℝ => (standardBump z : ℂ))
  let f : ℝ → ℂ := fourScaleGaussianRhoFrequency phiHat
    muMinus muPlus lamMinus lamPlus (nMultiplierFourScaleExponent γ)
  have hmuMinus : 0 < muMinus := by
    dsimp [muMinus]
    exact mul_pos (zpow_pos (by norm_num) _) ((γ.scales_spaced i 1) _).1
  have hmuPlus : 0 < muPlus := by
    dsimp [muPlus]
    exact mul_pos (zpow_pos (by norm_num) _) ((γ.scales_spaced i 1) _).1
  have hlamMinus : 0 < lamMinus := by
    dsimp [lamMinus]
    exact mul_pos (zpow_pos (by norm_num) _) ((γ.scales_spaced i 1) _).1
  have hlamPlus : 0 < lamPlus := by
    dsimp [lamPlus]
    exact mul_pos (zpow_pos (by norm_num) _) ((γ.scales_spaced i 1) _).1
  have hpow : (2 : ℝ) ^ (h + 1) = (2 : ℝ) ^ h * 2 := by
    rw [zpow_add₀ (by norm_num), zpow_one]
  have hscales : 2 * muMinus ≤ 2 * lamMinus ∧
      2 * lamMinus ≤ lamPlus ∧ lamPlus ≤ muPlus := by
    refine ⟨le_rfl, ?_, ?_⟩
    · dsimp [lamMinus, lamPlus]
      rw [hpow]
      apply le_of_eq
      ring
    · dsimp [lamPlus, muPlus]
      rw [hpow]
      calc
        (2 : ℝ) ^ h * 2 * a r = (2 : ℝ) ^ h * (2 * a r) := by ring
        _ ≤ (2 : ℝ) ^ h * a (r + 1) :=
          mul_le_mul_of_nonneg_left (γ.scales_spaced i 1 r).2 (by positivity)
  have hphiCont : Continuous phiHat := by
    exact aux_gaussianBumpDecomposition_phiHat_continuous
      (fun z : ℝ => (standardBump z : ℂ)) phiHat aux_standardBumpComplex_memW0 rfl
  have hfreqCont : Continuous f := by
    dsimp [f]
    exact aux_gaussianBumpDecomposition_rhoFrequency_continuous phiHat hphiCont
      (standardBumpProperties_fourierShape).2.2 hmuMinus hscales
  have hfreqSupport : HasCompactSupport f := by
    dsimp [f]
    exact aux_gaussianBumpDecomposition_rhoFrequency_compactSupport phiHat
      hlamMinus hlamPlus
      (closure_minimal (standardBumpProperties_fourierShape).2.1 isClosed_Icc)
      muMinus muPlus (nMultiplierFourScaleExponent γ)
  have hfreqInt : Integrable f := hfreqCont.integrable_of_hasCompactSupport hfreqSupport
  have hinvEq : FourierTransformInv.fourierInv f = nMultiplierRhoComplex γ hkn ι i j := by
    funext x
    simp [f, phiHat, r, h, a, muMinus, muPlus, lamMinus, lamPlus,
      nMultiplierRhoComplex, fourScaleGaussianRho, hzero, not_lt_of_ge hnegative.le]
  have hrhoComplexInt : Integrable (nMultiplierRhoComplex γ hkn ι i j) :=
    Auto.aux_memW0_integrable_of_addHaar
      (nMultiplierRhoComplex_memW0 γ hkn ι i j)
  have hinvInt : Integrable (FourierTransformInv.fourierInv f) := by
    rw [hinvEq]
    exact hrhoComplexInt
  have hfourierNeg : Integrable (fun x : ℝ => FourierTransform.fourier f (-x)) := by
    have hinvPoint : (fun x : ℝ => FourierTransformInv.fourierInv f x) =
        (fun x : ℝ => FourierTransform.fourier f (-x)) := by
      funext x
      exact Real.fourierInv_eq_fourier_neg f x
    rw [← hinvPoint]
    exact hinvInt
  have hfourierInt : Integrable (FourierTransform.fourier f) := by
    simpa only [neg_neg] using hfourierNeg.comp_neg
  have hinversion : FourierTransform.fourier (FourierTransformInv.fourierInv f) = f :=
    hfreqCont.fourier_fourierInv_eq hfreqInt hfourierInt
  have hfzero : f 0 = 0 := by
    dsimp [f, phiHat]
    simp [fourScaleGaussianRhoFrequency,
      (standardBumpProperties_fourierShape).2.2 0 (by norm_num)]
  have hcomplexZero : (∫ x : ℝ, FourierTransformInv.fourierInv f x) = 0 := by
    have hzeroEval := congrFun hinversion 0
    rw [Real.fourier_real_eq] at hzeroEval
    simpa [hfzero] using hzeroEval
  have hrhoComplexZero : (∫ x : ℝ, nMultiplierRhoComplex γ hkn ι i j x) = 0 := by
    rw [← hinvEq]
    exact hcomplexZero
  have hrealZero : (∫ x : ℝ, (nMultiplierRhoComplex γ hkn ι i j x).re) = 0 := by
    change (∫ x : ℝ, RCLike.re (nMultiplierRhoComplex γ hkn ι i j x)) = 0
    rw [integral_re hrhoComplexInt, hrhoComplexZero]
    rfl
  simpa [nMultiplierRho] using hrealZero
end Auto.aux_caseTwo
