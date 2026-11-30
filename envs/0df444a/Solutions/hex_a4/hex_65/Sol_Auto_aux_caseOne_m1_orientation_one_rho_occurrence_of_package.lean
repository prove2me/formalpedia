-- Prove2me | solution 1 for Auto.aux_caseOne_m1_orientation_one_rho_occurrence_of_package
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:23:20.318004+00:00
-- url     : https://prove2.me/submissions/9aa96110-8af8-4e36-8c75-9c3abe857d84

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_29.hex_2e.Thm_Auto_aux_caseOne_m1_distanceBall_scale_ratio_le
public import Theorems.hex_08.hex_6e.Thm_Auto_aux_caseOne_m1_orientation_one_rho_occurrence
public import Theorems.hex_dd.hex_da.Thm_Auto_aux_caseOne_m1_hminloss_of_distanceBall

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (hpositive : 0 < ι.1.1)
    (P : Multiset (SequencePair × Fin 2)) (hP : aux_HKernelGaussianBound γ i P)
    (q : SequencePair × Fin 2) (hqmem : q ∈ P) (hqu : q.2 = 1)
    (lambda : ℝ)
    (hlambda : lambda = (2 : ℝ) ^ ι.1.1 *
      γ.scales i 1 (j + (geometricDelta γ : ℤ))) (w₀ w₁ : ℝ) :
    (∫ p : ℝ,
      |nMultiplierRho γ hkn ι i j (w₀ + p) - nMultiplierRho γ hkn ι i j w₀| *
        aux_kernelBracketProduct q j (-w₁ - p, w₁ - p)) ≤
      (4 * Real.pi * C_standardBumpPropertiesTilde 0 2 *
        C_meanFourScaleGaussianKernel 2 * (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)) *
          Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
          (scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * lambda) (Real.sqrt 2 * w₀) *
            scaledBracketBumpReal (3 / 2 : ℝ) (q.1 1 j) (Real.sqrt 2 * w₁)) := by
  rcases hP.1 q hqmem with ⟨hqball₀, hqball₁⟩
  have hlambda_pos : 0 < lambda := by
    rw [hlambda]
    exact mul_pos (zpow_pos (by norm_num) _) ((γ.scales_spaced i 1) _).1
  have hratio := aux_caseOne_m1_distanceBall_scale_ratio_le
    (γ.scales_spaced i 1) hqball₀ ι.1.1 j
  have hpowle : (2 : ℝ) ^ (-ι.1.1) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have ht₀lambda : q.1 0 j ≤ lambda := by
    apply (div_le_one₀ hlambda_pos).mp
    rw [hlambda]
    exact hratio.trans hpowle
  exact aux_caseOne_m1_orientation_one_rho_occurrence
    (γ := γ) (hkn := hkn) (ι := ι) (i := i) (j := j)
    (hzero := ne_of_gt hpositive) (hpositive := hpositive) (q := q)
    (hq₀ := hqball₀.1) (hq₁ := hqball₁.1) (hqu := hqu)
    (lambda := lambda)
    (r := Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2))
    (hlambda := hlambda) (hr := Real.rpow_nonneg (by norm_num) _)
    (hminloss := aux_caseOne_m1_hminloss_of_distanceBall
      (γ := γ) (ι := ι) (i := i) (j := j) (hpositive := hpositive)
      (q := q) (hq₀ := hqball₀.1) (hqball := hqball₀)
      (lambda := lambda) (hlambda := hlambda))
    (ht₀lambda := ht₀lambda) (w₀ := w₀) (w₁ := w₁)
end Auto
