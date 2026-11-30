-- Prove2me | solution 1 for Auto.aux_caseOne_preGaussian_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:25:16.865281+00:00
-- url     : https://prove2.me/submissions/043ead74-78f3-4f55-b3f3-f7d3d8ee844c

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_9a.hex_84.Thm_Auto_aux_caseOne_outer_from_occurrences
public import Theorems.hex_66.hex_de.Thm_Auto_aux_caseOne_HPackage_explicit
public import Theorems.hex_29.hex_e4.Thm_Auto_aux_caseOne_occurrence_uniform
public import Theorems.hex_a0.hex_6b.Thm_Auto_aux_caseOne_multiset_slot_sum_reindex
public import Theorems.hex_8b.hex_2c.Thm_Auto_aux_caseOne_raw_occurrence_integrable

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
    (i : Fin γ.k) (j : ℤ) (hpositive : 0 < ι.1.1) (w₀ w₁ : ℝ) :
    |nMultiplier γ hkn ι i j (w₀ - w₁, w₀ + w₁)| ≤
      C_hKernelEstimateGaussianDomination *
        ((32 * Real.pi * C_standardBumpPropertiesTilde 0 2 *
          C_meanFourScaleGaussianKernel 2) *
          Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
          max (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)
            (4 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
              C_twoBumpEstimate (3 / 2) (3 / 2))) *
        ∑ b ∈ caseOneB,
          aux_caseOneSlotProduct j (w₀ - w₁, w₀ + w₁)
            (caseOneSlotNat γ ι i b) := by
  classical
  let P : Multiset (SequencePair × Fin 2) := aux_hKernelGaussianMultiset γ i
  let D : ℝ := (32 * Real.pi * C_standardBumpPropertiesTilde 0 2 *
    C_meanFourScaleGaussianKernel 2) *
    Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
    max (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)
      (4 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
        C_twoBumpEstimate (3 / 2) (3 / 2))
  let S : (SequencePair × Fin 2) → ℝ := fun q => ∑ r : Fin 5,
    aux_caseOneExactSlotTerm (caseOneLambda γ ι i) q j
      (w₀ - w₁, w₀ + w₁) r
  have hP : aux_HKernelGaussianBound γ i P := by
    dsimp [P]
    exact aux_caseOne_HPackage_explicit γ i
  have hint : ∀ q ∈ P, Integrable (fun p : ℝ =>
      |nMultiplierRho γ hkn ι i j (w₀ + p) - nMultiplierRho γ hkn ι i j w₀| *
        aux_kernelBracketProduct q j (-w₁ - p, w₁ - p)) := by
    intro q hq
    exact aux_caseOne_raw_occurrence_integrable γ hkn ι i j hpositive P hP q hq w₀ w₁
  have hocc : ∀ q ∈ P, (∫ p : ℝ,
      |nMultiplierRho γ hkn ι i j (w₀ + p) - nMultiplierRho γ hkn ι i j w₀| *
        aux_kernelBracketProduct q j (-w₁ - p, w₁ - p)) ≤ D * S q := by
    intro q hq
    dsimp [D, S]
    exact aux_caseOne_occurrence_uniform γ hkn ι i j hpositive P hP q hq w₀ w₁
  have houter := aux_caseOne_outer_from_occurrences γ hkn ι i j w₀ w₁
    P hP D S hint hocc
  have hreindex : (P.map S).sum = ∑ b ∈ caseOneB,
      aux_caseOneSlotProduct j (w₀ - w₁, w₀ + w₁) (caseOneSlotNat γ ι i b) := by
    dsimp [P, S]
    exact aux_caseOne_multiset_slot_sum_reindex γ ι i j (w₀ - w₁, w₀ + w₁)
  calc
    |nMultiplier γ hkn ι i j (w₀ - w₁, w₀ + w₁)| ≤
        C_hKernelEstimateGaussianDomination * D * (P.map S).sum := houter
    _ = C_hKernelEstimateGaussianDomination * D *
        ∑ b ∈ caseOneB,
          aux_caseOneSlotProduct j (w₀ - w₁, w₀ + w₁)
            (caseOneSlotNat γ ι i b) := by rw [hreindex]
    _ = _ := by rfl
end Auto
