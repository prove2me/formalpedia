-- Prove2me | solution 1 for Auto.aux_caseOne_outer_from_occurrences
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:21:45.270539+00:00
-- url     : https://prove2.me/submissions/09cd27e0-3a32-4caa-9d28-baab77d8fe98

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_20.hex_2b.Thm_Auto_aux_C_hKernelEstimateGaussianDomination_nonneg
public import Theorems.hex_31.hex_3b.Thm_Auto_aux_caseOne_finite_multiset_integral_bridge
public import Theorems.hex_9f.hex_f3.Thm_Auto_aux_caseOne_multiset_sum_le_scaled
public import Theorems.hex_25.hex_99.Thm_Auto_aux_nMultiplier_caseOne_cancellation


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
    (i : Fin γ.k) (j : ℤ) (w₀ w₁ : ℝ)
    (P : Multiset (SequencePair × Fin 2)) (hP : aux_HKernelGaussianBound γ i P)
    (D : ℝ) (S : (SequencePair × Fin 2) → ℝ)
    (hint : ∀ q ∈ P, Integrable (fun p : ℝ =>
      |nMultiplierRho γ hkn ι i j (w₀ + p) - nMultiplierRho γ hkn ι i j w₀| *
        aux_kernelBracketProduct q j (-w₁ - p, w₁ - p)))
    (hocc : ∀ q ∈ P, (∫ p : ℝ,
      |nMultiplierRho γ hkn ι i j (w₀ + p) - nMultiplierRho γ hkn ι i j w₀| *
        aux_kernelBracketProduct q j (-w₁ - p, w₁ - p)) ≤ D * S q) :
    |nMultiplier γ hkn ι i j (w₀ - w₁, w₀ + w₁)| ≤
      C_hKernelEstimateGaussianDomination * D * (P.map S).sum := by
  rw [aux_nMultiplier_caseOne_cancellation]
  let rho : ℝ → ℝ := fun p =>
    |nMultiplierRho γ hkn ι i j (w₀ + p) - nMultiplierRho γ hkn ι i j w₀|
  let H : ℝ → ℝ := fun p => |hMultiplier γ i j (-w₁ - p, w₁ - p)|
  let B : (SequencePair × Fin 2) → ℝ → ℝ := fun q p =>
    aux_kernelBracketProduct q j (-w₁ - p, w₁ - p)
  have hHbound (p : ℝ) : H p ≤ C_hKernelEstimateGaussianDomination *
      (P.map fun q => B q p).sum := by
    dsimp [H, B]
    exact hP.2.2 (-w₁ - p, w₁ - p) j
  have hbridge := aux_caseOne_finite_multiset_integral_bridge P
    C_hKernelEstimateGaussianDomination rho H B
    aux_C_hKernelEstimateGaussianDomination_nonneg (fun p => abs_nonneg _)
    (fun p => abs_nonneg _) hHbound (by
      intro q hq
      simpa [rho, B] using hint q hq)
  have hsum := aux_caseOne_multiset_sum_le_scaled P
    (fun q => ∫ p : ℝ, rho p * B q p) S D (by
      intro q hq
      simpa [rho, B] using hocc q hq)
  calc
    |∫ p : ℝ,
        (nMultiplierRho γ hkn ι i j (w₀ + p) - nMultiplierRho γ hkn ι i j w₀) *
          hMultiplier γ i j (-w₁ - p, w₁ - p)| ≤
        ∫ p : ℝ,
          |(nMultiplierRho γ hkn ι i j (w₀ + p) - nMultiplierRho γ hkn ι i j w₀) *
            hMultiplier γ i j (-w₁ - p, w₁ - p)| :=
      abs_integral_le_integral_abs
    _ = ∫ p : ℝ, rho p * H p := by
      apply integral_congr_ae
      filter_upwards [] with p
      simp [rho, H, abs_mul]
    _ ≤ C_hKernelEstimateGaussianDomination *
        (P.map fun q => ∫ p : ℝ, rho p * B q p).sum := hbridge
    _ ≤ C_hKernelEstimateGaussianDomination * (D * (P.map S).sum) :=
      mul_le_mul_of_nonneg_left hsum aux_C_hKernelEstimateGaussianDomination_nonneg
    _ = C_hKernelEstimateGaussianDomination * D * (P.map S).sum := by ring
end Auto
