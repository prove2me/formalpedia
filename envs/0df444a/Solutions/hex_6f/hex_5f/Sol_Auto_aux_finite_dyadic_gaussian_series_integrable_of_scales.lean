-- Prove2me | solution 1 for Auto.aux_finite_dyadic_gaussian_series_integrable_of_scales
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:18:52.168053+00:00
-- url     : https://prove2.me/submissions/7063cd77-e195-4cfa-a27b-660a9351ce6a

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_dc.hex_4c.Thm_Auto_aux_finite_dyadic_gaussian_series_integrable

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
      scales b m r k = (2 : ℝ) ^ (m r) * p b r k)
    (j : ℤ) :
    Integrable (fun v : RealPlane => ∑' m : Fin 2 → ℕ,
      aux_gaussianDominationWeight m *
        ∑ b ∈ B, aux_dominatingGaussianTerm (scales b m) (u b) j v) := by
  have hbase := aux_finite_dyadic_gaussian_series_integrable B p hp u j
  have hfun :
      (fun v : RealPlane => ∑' m : Fin 2 → ℕ,
        aux_gaussianDominationWeight m *
          ∑ b ∈ B, aux_dominatingGaussianTerm (scales b m) (u b) j v) =
        (fun v : RealPlane => ∑' m : Fin 2 → ℕ,
          aux_gaussianDominationWeight m *
            ∑ b ∈ B, aux_dominatingGaussianTerm
              (fun r k => (2 : ℝ) ^ (m r) * p b r k) (u b) j v) := by
    funext v
    apply tsum_congr
    intro m
    congr 1
    apply Finset.sum_congr rfl
    intro b hb
    congr 2
    funext r k
    exact hscales b hb m r k
  rw [hfun]
  exact hbase
end Auto
