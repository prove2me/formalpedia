-- Prove2me | solution 1 for Auto.gaussDominationCase1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:26:15.135816+00:00
-- url     : https://prove2.me/submissions/9baab704-cabc-4507-a269-1552e3714b77

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_20.hex_2b.Thm_Auto_aux_C_hKernelEstimateGaussianDomination_nonneg
public import Theorems.hex_52.hex_9d.Thm_Auto_caseOneSlotNat_spaced
public import Theorems.hex_76.hex_fb.Thm_Auto_caseOne_witness_side_conditions
public import Theorems.hex_4c.hex_c8.Thm_Auto_aux_finite_dyadic_gaussian_series
public import Theorems.hex_a8.hex_44.Thm_Auto_aux_caseOne_meanFour_nonneg
public import Theorems.hex_ba.hex_f9.Thm_Auto_aux_caseOne_twoBump_nonneg
public import Theorems.hex_7e.hex_31.Thm_Auto_aux_caseOne_preGaussian_bound
public import Theorems.hex_f5.hex_f7.Thm_Auto_aux_caseOne_slot_sum_gaussian_majorant

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (i : Fin γ.k)
    (ι : MultiplierIndex γ) (hpositive : 0 < ι.1.1) (_hvertical : ι.1.2 = 0) :
    aux_GaussianDominationConclusion γ hkn i ι (C_gaussDominationCase1) := by
  classical
  rcases caseOne_witness_side_conditions γ ι i hpositive with ⟨hcard, hscales, hdistance⟩
  have hbaseScales : ∀ b ∈ caseOneB, ∀ r : Fin 2,
      SpacedSequence ((caseOneSlotNat γ ι i b).1 r) := by
    intro b hb r
    exact caseOneSlotNat_spaced γ ι i b r
  have htail := aux_finite_dyadic_gaussian_series caseOneB
    (fun b => (caseOneSlotNat γ ι i b).1) hbaseScales
    (caseOneOrientation γ ι i) (caseOneScales γ ι i) (by
      intro b hb m r k
      rfl)
  refine ⟨{
    B := caseOneB
    card_le := hcard
    orientation := caseOneOrientation γ ι i
    scales := caseOneScales γ ι i
    scales_in_A := hscales
    distance_bound := hdistance
    estimate := ?_
    series_summable := htail.1
    series_integrable := htail.2
  }⟩
  intro j v
  let w₀ : ℝ := (v.1 + v.2) / 2
  let w₁ : ℝ := (v.2 - v.1) / 2
  have hv : (w₀ - w₁, w₀ + w₁) = v := by
    ext <;> dsimp [w₀, w₁] <;> ring
  have hpre := aux_caseOne_preGaussian_bound γ hkn ι i j hpositive w₀ w₁
  have hslot := aux_caseOne_slot_sum_gaussian_majorant γ ι i j (w₀ - w₁, w₀ + w₁)
  have hstd : 0 ≤ C_standardBumpPropertiesTilde 0 2 := by
    rw [show C_standardBumpPropertiesTilde 0 2 = (2 : ℝ) ^ (18 : ℕ) by
      norm_num [C_standardBumpPropertiesTilde]]
    positivity
  have hK : 0 ≤ max (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)
      (4 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
        C_twoBumpEstimate (3 / 2) (3 / 2)) :=
    (add_nonneg aux_caseOne_twoBump_nonneg (by norm_num)).trans (le_max_left _ _)
  have hD : 0 ≤ (32 * Real.pi * C_standardBumpPropertiesTilde 0 2 *
      C_meanFourScaleGaussianKernel 2) *
      Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
      max (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)
        (4 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
          C_twoBumpEstimate (3 / 2) (3 / 2)) := by
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hstd)
          aux_caseOne_meanFour_nonneg)
        (Real.rpow_nonneg (by norm_num) _)) hK
  have hprecoeff : 0 ≤ C_hKernelEstimateGaussianDomination *
      ((32 * Real.pi * C_standardBumpPropertiesTilde 0 2 *
        C_meanFourScaleGaussianKernel 2) *
        Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
        max (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)
          (4 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
            C_twoBumpEstimate (3 / 2) (3 / 2))) :=
    mul_nonneg aux_C_hKernelEstimateGaussianDomination_nonneg hD
  calc
    |nMultiplier γ hkn ι i j v| =
        |nMultiplier γ hkn ι i j (w₀ - w₁, w₀ + w₁)| := by rw [hv]
    _ ≤ C_hKernelEstimateGaussianDomination *
        ((32 * Real.pi * C_standardBumpPropertiesTilde 0 2 *
          C_meanFourScaleGaussianKernel 2) *
          Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
          max (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)
            (4 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
              C_twoBumpEstimate (3 / 2) (3 / 2))) *
        ∑ b ∈ caseOneB,
          aux_caseOneSlotProduct j (w₀ - w₁, w₀ + w₁)
            (caseOneSlotNat γ ι i b) := hpre
    _ ≤ C_hKernelEstimateGaussianDomination *
        ((32 * Real.pi * C_standardBumpPropertiesTilde 0 2 *
          C_meanFourScaleGaussianKernel 2) *
          Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
          max (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)
            (4 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
              C_twoBumpEstimate (3 / 2) (3 / 2))) *
        ((8 * Real.exp (2 * Real.pi)) *
          ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m *
            ∑ b ∈ caseOneB,
              aux_dominatingGaussianTerm (caseOneScales γ ι i b m)
                (caseOneOrientation γ ι i b) j (w₀ - w₁, w₀ + w₁)) :=
      mul_le_mul_of_nonneg_left hslot hprecoeff
    _ = (C_gaussDominationCase1) *
        Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
        ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m *
          ∑ b ∈ caseOneB,
            aux_dominatingGaussianTerm (caseOneScales γ ι i b m)
              (caseOneOrientation γ ι i b) j (w₀ - w₁, w₀ + w₁) := by
      unfold C_gaussDominationCase1
      norm_num
      ring
    _ = _ := by rw [hv]
end Auto
