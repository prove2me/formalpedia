-- Prove2me | solution 1 for Auto.aux_caseTwo.scratch_nMultiplierRho_negative_decay_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:02:49.256403+00:00
-- url     : https://prove2.me/submissions/43e42546-14f3-4b04-bb7c-e4cf8590f253

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_39.hex_a5.Thm_Auto_aux_C_standardBumpPropertiesTilde_mono
public import Theorems.hex_69.hex_9c.Thm_Auto_aux_standardBumpComplex_fourier_contDiff
public import Theorems.hex_c0.hex_ef.Thm_Auto_aux_standardBumpComplex_memW0
public import Theorems.hex_a1.hex_93.Thm_Auto_aux_standardBumpMultiplier_iteratedDeriv_le_high
public import Theorems.hex_8c.hex_40.Thm_Auto_aux_standardBumpMultiplier_iteratedDeriv_le_low
public import Theorems.hex_fd.hex_fd.Thm_Auto_fourScaleGaussianKernel
public import Theorems.hex_ae.hex_f7.Thm_Auto_nMultiplierFourScaleExponent_memIco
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
    (i : Fin γ.k) (j : ℤ) (hzero : ι.1.1 ≠ 0) (hnegative : ι.1.1 < 0)
    (x : ℝ) :
    |nMultiplierRho γ hkn ι i j x| ≤
      C_standardBumpPropertiesTilde 0 3 * C_fourScaleGaussianKernel 3 *
        (scaledBracketBump 3
          ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) x +
        scaledBracketBump 3
          ((2 : ℝ) ^ (ι.1.1 + 1) * γ.scales i 1
            (j - (geometricDelta γ : ℤ) - 1)) x) := by
  let r : ℤ := j - (geometricDelta γ : ℤ) - 1
  let h : ℤ := ι.1.1
  let a : ℤ → ℝ := γ.scales i 1
  let muMinus : ℝ := (2 : ℝ) ^ h * a r
  let muPlus : ℝ := (2 : ℝ) ^ h * a (r + 1)
  let lamMinus : ℝ := (2 : ℝ) ^ h * a r
  let lamPlus : ℝ := (2 : ℝ) ^ (h + 1) * a r
  have hnu : nMultiplierFourScaleExponent γ ∈ Set.Ico (-1 : ℝ) 0 :=
    nMultiplierFourScaleExponent_memIco γ
  have hpow : (2 : ℝ) ^ (h + 1) = (2 : ℝ) ^ h * 2 := by
    rw [zpow_add₀ (by norm_num), zpow_one]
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
  have hphiBound : ∀ m : ℕ, m ≤ 3 → ∀ xi : ℝ,
      ‖iteratedDeriv m
        (FourierTransform.fourier (fun z : ℝ => (standardBump z : ℂ))) xi‖ ≤
        C_standardBumpPropertiesTilde 0 3 := by
    intro m hm xi
    have hraw : ‖iteratedDeriv m
        (fun u : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) ^ 0 *
          FourierTransform.fourier (fun z : ℝ => (standardBump z : ℂ)) u) xi‖ ≤
        C_standardBumpPropertiesTilde 0 m := by
      by_cases hlow : m ≤ 2
      · exact aux_standardBumpMultiplier_iteratedDeriv_le_low 0 m hlow xi
      · exact aux_standardBumpMultiplier_iteratedDeriv_le_high 0 m (by omega) xi
    simpa only [zero_mul, zero_add, pow_zero, one_mul] using
      hraw.trans (aux_C_standardBumpPropertiesTilde_mono 0 m 3 hm)
  have hcomplex := fourScaleGaussianKernel (C_standardBumpPropertiesTilde 0 3) 3
    (by norm_num) (fun z : ℝ => (standardBump z : ℂ))
    (FourierTransform.fourier (fun z : ℝ => (standardBump z : ℂ)))
    aux_standardBumpComplex_memW0 rfl (by norm_num [C_standardBumpPropertiesTilde])
    (closure_minimal (standardBumpProperties_fourierShape).2.1 isClosed_Icc)
    (standardBumpProperties_fourierShape).2.2
    (aux_standardBumpComplex_fourier_contDiff.of_le (WithTop.coe_le_coe.mpr le_top))
    hphiBound muMinus muPlus lamMinus lamPlus (nMultiplierFourScaleExponent γ)
    hmuMinus hmuPlus hlamMinus hlamPlus hscales hnu
  have hreal :
      |(fourScaleGaussianRho
          (FourierTransform.fourier (fun z : ℝ => (standardBump z : ℂ)))
          muMinus muPlus lamMinus lamPlus (nMultiplierFourScaleExponent γ) x).re| ≤
        C_standardBumpPropertiesTilde 0 3 * C_fourScaleGaussianKernel 3 *
          (scaledBracketBump 3 lamMinus x + scaledBracketBump 3 lamPlus x) := by
    calc
      |(fourScaleGaussianRho
          (FourierTransform.fourier (fun z : ℝ => (standardBump z : ℂ)))
          muMinus muPlus lamMinus lamPlus (nMultiplierFourScaleExponent γ) x).re| ≤
          ‖fourScaleGaussianRho
            (FourierTransform.fourier (fun z : ℝ => (standardBump z : ℂ)))
            muMinus muPlus lamMinus lamPlus (nMultiplierFourScaleExponent γ) x‖ := by
        exact Complex.abs_re_le_norm _
      _ ≤ _ := hcomplex.2 x
  simpa [r, h, a, muMinus, muPlus, lamMinus, lamPlus,
    nMultiplierRho, nMultiplierRhoComplex, hzero,
    not_lt_of_ge hnegative.le] using hreal
end Auto.aux_caseTwo
