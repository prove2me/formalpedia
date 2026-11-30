-- Prove2me | solution 1 for Auto.aux_caseOne_raw_occurrence_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:20:43.927115+00:00
-- url     : https://prove2.me/submissions/11e1283e-6356-46b1-86c5-8b0c189f16a5

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_7a.hex_84.Thm_Auto_aux_kernelBracketProduct_nonneg
public import Theorems.hex_2f.hex_62.Thm_Auto_aux_nMultiplierRho_positive_difference_bound
public import Theorems.hex_e0.hex_16.Thm_Auto_aux_caseOne_kernelBracketProduct_integrable
public import Theorems.hex_a8.hex_44.Thm_Auto_aux_caseOne_meanFour_nonneg
public import Theorems.hex_c5.hex_74.Thm_Auto_MemW0_aux_continuous
public import Theorems.hex_92.hex_19.Thm_Auto_aux_derivativeDiagonalSquareRoot_scaledBracketBump_two_le_inv
public import Theorems.hex_22.hex_05.Thm_Auto_aux_scaledBracketBump_nonneg
public import Theorems.hex_27.hex_d2.Thm_Auto_nMultiplierRho_memW0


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
    (q : SequencePair × Fin 2) (hqmem : q ∈ P) (w₀ w₁ : ℝ) :
    Integrable (fun p : ℝ =>
      |nMultiplierRho γ hkn ι i j (w₀ + p) - nMultiplierRho γ hkn ι i j w₀| *
        aux_kernelBracketProduct q j (-w₁ - p, w₁ - p)) := by
  let lambda : ℝ := caseOneLambda γ ι i j
  have hlambda : lambda = (2 : ℝ) ^ ι.1.1 *
      γ.scales i 1 (j + (geometricDelta γ : ℤ)) := by rfl
  have hlambda_pos : 0 < lambda := by
    rw [hlambda]
    exact mul_pos (zpow_pos (by norm_num) _) ((γ.scales_spaced i 1) _).1
  rcases hP.1 q hqmem with ⟨hq₀, hq₁⟩
  have hq : ∀ r : Fin 2, SpacedSequence (q.1 r) := by
    intro r
    fin_cases r
    · exact hq₀.1
    · exact hq₁.1
  let M₀ : ℝ := C_standardBumpPropertiesTilde 0 2 * C_meanFourScaleGaussianKernel 2
  have hstd : 0 ≤ C_standardBumpPropertiesTilde 0 2 := by
    rw [show C_standardBumpPropertiesTilde 0 2 = (2 : ℝ) ^ (18 : ℕ) by
      norm_num [C_standardBumpPropertiesTilde]]
    positivity
  have hM₀ : 0 ≤ M₀ := by
    dsimp [M₀]
    exact mul_nonneg hstd aux_caseOne_meanFour_nonneg
  let M : ℝ := M₀ * (2 * lambda⁻¹)
  have hM : 0 ≤ M := by
    dsimp [M]
    exact mul_nonneg hM₀ (mul_nonneg (by norm_num) (inv_nonneg.mpr hlambda_pos.le))
  let B : ℝ → ℝ := fun p => aux_kernelBracketProduct q j (-w₁ - p, w₁ - p)
  have hB : Integrable B := by
    dsimp [B]
    exact aux_caseOne_kernelBracketProduct_integrable q j w₁ hq₀.1 hq₁.1
  have hrhoCont : Continuous (nMultiplierRho γ hkn ι i j) :=
    (nMultiplierRho_memW0 γ hkn ι i j).aux_continuous
  have hdiffCont : Continuous (fun p : ℝ =>
      nMultiplierRho γ hkn ι i j (w₀ + p) - nMultiplierRho γ hkn ι i j w₀) :=
    (hrhoCont.comp (continuous_const.add continuous_id)).sub continuous_const
  have hsum_nonneg (p : ℝ) : 0 ≤
      scaledBracketBump 2 lambda (w₀ + p) + scaledBracketBump 2 lambda w₀ :=
    add_nonneg
      (aux_scaledBracketBump_nonneg 2 hlambda_pos _)
      (aux_scaledBracketBump_nonneg 2 hlambda_pos _)
  have hsum_bound (p : ℝ) :
      scaledBracketBump 2 lambda (w₀ + p) + scaledBracketBump 2 lambda w₀ ≤
        2 * lambda⁻¹ := by
    calc
      scaledBracketBump 2 lambda (w₀ + p) + scaledBracketBump 2 lambda w₀ ≤
          lambda⁻¹ + lambda⁻¹ :=
        add_le_add
          (aux_derivativeDiagonalSquareRoot_scaledBracketBump_two_le_inv hlambda_pos)
          (aux_derivativeDiagonalSquareRoot_scaledBracketBump_two_le_inv hlambda_pos)
      _ = 2 * lambda⁻¹ := by ring
  have hrho_bound (p : ℝ) :
      |nMultiplierRho γ hkn ι i j (w₀ + p) - nMultiplierRho γ hkn ι i j w₀| ≤ M := by
    have hraw := aux_nMultiplierRho_positive_difference_bound γ hkn ι i j
      (ne_of_gt hpositive) hpositive w₀ p
    rw [← hlambda] at hraw
    calc
      |nMultiplierRho γ hkn ι i j (w₀ + p) - nMultiplierRho γ hkn ι i j w₀| ≤
          M₀ * min 1 (2 * Real.pi * lambda⁻¹ * |p|) *
            (scaledBracketBump 2 lambda (w₀ + p) + scaledBracketBump 2 lambda w₀) := by
        simpa [M₀, mul_assoc] using hraw
      _ ≤ M₀ * (scaledBracketBump 2 lambda (w₀ + p) + scaledBracketBump 2 lambda w₀) := by
        calc
          M₀ * min 1 (2 * Real.pi * lambda⁻¹ * |p|) *
              (scaledBracketBump 2 lambda (w₀ + p) + scaledBracketBump 2 lambda w₀) =
              M₀ * (min 1 (2 * Real.pi * lambda⁻¹ * |p|) *
                (scaledBracketBump 2 lambda (w₀ + p) +
                  scaledBracketBump 2 lambda w₀)) := by
            ring
          _ ≤ M₀ * (1 *
                (scaledBracketBump 2 lambda (w₀ + p) + scaledBracketBump 2 lambda w₀)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (min_le_left _ _) (hsum_nonneg p)) hM₀
          _ = M₀ * (scaledBracketBump 2 lambda (w₀ + p) +
              scaledBracketBump 2 lambda w₀) := by ring
      _ ≤ M := by
        dsimp [M]
        exact mul_le_mul_of_nonneg_left (hsum_bound p) hM₀
  have hmajor : Integrable (fun p : ℝ => M * B p) := hB.const_mul M
  refine hmajor.mono' ?_ ?_
  · exact hdiffCont.abs.aestronglyMeasurable.mul hB.aestronglyMeasurable
  · filter_upwards [] with p
    have hBnon : 0 ≤ B p := by
      dsimp [B]
      exact aux_kernelBracketProduct_nonneg q hq j _
    have hfnon : 0 ≤
        |nMultiplierRho γ hkn ι i j (w₀ + p) - nMultiplierRho γ hkn ι i j w₀| * B p :=
      mul_nonneg (abs_nonneg _) hBnon
    have hle := mul_le_mul_of_nonneg_right (hrho_bound p) hBnon
    change ‖|nMultiplierRho γ hkn ι i j (w₀ + p) -
        nMultiplierRho γ hkn ι i j w₀| * B p‖ ≤ M * B p
    simpa only [Real.norm_eq_abs, abs_of_nonneg hfnon] using hle
end Auto
