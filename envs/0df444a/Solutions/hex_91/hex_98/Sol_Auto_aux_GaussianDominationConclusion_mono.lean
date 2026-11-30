-- Prove2me | solution 1 for Auto.aux_GaussianDominationConclusion_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:08:33.886855+00:00
-- url     : https://prove2.me/submissions/19945837-2c74-429e-9d2a-7debff37d96d

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_d6.hex_00.Thm_Auto_aux_gaussianDominationWeight_nonneg
public import Theorems.hex_40.hex_ed.Thm_Auto_aux_dominatingGaussianTerm_nonneg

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
    (ι : MultiplierIndex γ) {C C' : ℝ} (hCC' : C ≤ C') :
    aux_GaussianDominationConclusion γ hkn i ι C →
      aux_GaussianDominationConclusion γ hkn i ι C' := by
  rintro ⟨w⟩
  refine ⟨{
    B := w.B
    card_le := w.card_le
    orientation := w.orientation
    scales := w.scales
    scales_in_A := w.scales_in_A
    distance_bound := w.distance_bound
    estimate := ?_
    series_summable := w.series_summable
    series_integrable := w.series_integrable
  }⟩
  intro j v
  have hseries : 0 ≤ ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m *
      ∑ b ∈ w.B, aux_dominatingGaussianTerm (w.scales b m) (w.orientation b) j v := by
    apply tsum_nonneg
    intro m
    apply mul_nonneg (aux_gaussianDominationWeight_nonneg m)
    apply Finset.sum_nonneg
    intro b hb
    exact aux_dominatingGaussianTerm_nonneg (w.scales b m)
      (w.scales_in_A b hb m) (w.orientation b) j v
  have hfactor : 0 ≤ Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
      ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m *
        ∑ b ∈ w.B, aux_dominatingGaussianTerm (w.scales b m) (w.orientation b) j v :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) hseries
  calc
    |nMultiplier γ hkn ι i j v| ≤
        C * Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
          ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m *
            ∑ b ∈ w.B, aux_dominatingGaussianTerm (w.scales b m) (w.orientation b) j v :=
      w.estimate j v
    _ = C * (Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
          ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m *
            ∑ b ∈ w.B, aux_dominatingGaussianTerm (w.scales b m) (w.orientation b) j v) := by
      ring
    _ ≤ C' * (Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
          ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m *
            ∑ b ∈ w.B, aux_dominatingGaussianTerm (w.scales b m) (w.orientation b) j v) :=
      mul_le_mul_of_nonneg_right hCC' hfactor
    _ = C' * Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
          ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m *
            ∑ b ∈ w.B, aux_dominatingGaussianTerm (w.scales b m) (w.orientation b) j v := by
      ring
end Auto
