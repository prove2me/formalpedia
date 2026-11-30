-- Prove2me | solution 1 for Auto.aux_finite_dyadic_gaussian_series
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:51.111134+00:00
-- url     : https://prove2.me/submissions/195190a8-9ea6-4efc-80ce-fa45157f7604

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_aa.hex_87.Thm_Auto_aux_finite_dyadic_gaussian_series_summable_of_scales
public import Theorems.hex_6f.hex_5f.Thm_Auto_aux_finite_dyadic_gaussian_series_integrable_of_scales

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution
    (B : Finset ℕ) (p : ℕ → SequencePair)
    (hp : ∀ b ∈ B, ∀ r : Fin 2, SpacedSequence (p b r))
    (u : ℕ → Fin 2) (scales : ℕ → (Fin 2 → ℕ) → SequencePair)
    (hscales : ∀ b ∈ B, ∀ m r k,
      scales b m r k = (2 : ℝ) ^ (m r) * p b r k) :
    (∀ j : ℤ, ∀ v : RealPlane,
      Summable (fun m : Fin 2 → ℕ =>
        aux_gaussianDominationWeight m *
          ∑ b ∈ B, aux_dominatingGaussianTerm (scales b m) (u b) j v)) ∧
    (∀ j : ℤ, Integrable (fun v : RealPlane => ∑' m : Fin 2 → ℕ,
      aux_gaussianDominationWeight m *
        ∑ b ∈ B, aux_dominatingGaussianTerm (scales b m) (u b) j v)) := by
  constructor
  · intro j v
    exact aux_finite_dyadic_gaussian_series_summable_of_scales
      B p hp u scales hscales j v
  · intro j
    exact aux_finite_dyadic_gaussian_series_integrable_of_scales
      B p hp u scales hscales j
end Auto
