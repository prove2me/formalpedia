-- Prove2me | solution 1 for Auto.caseOne_witness_side_conditions
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:20:13.498135+00:00
-- url     : https://prove2.me/submissions/ab177e34-73b5-44b0-902c-7ad489a7b06f

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_23.hex_04.Thm_Auto_caseOneB_card
public import Theorems.hex_4a.hex_42.Thm_Auto_caseOneScales_spaced
public import Theorems.hex_f0.hex_24.Thm_Auto_caseOneScales_distance_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (hpositive : 0 < ι.1.1) :
    caseOneB.card ≤ C_gaussianDominationCombinedCard ∧
      (∀ b ∈ caseOneB, ∀ m : Fin 2 → ℕ, ∀ r : Fin 2,
        SpacedSequence (caseOneScales γ ι i b m r)) ∧
      (∀ b ∈ caseOneB, ∀ m : Fin 2 → ℕ,
        sequencePairDistance (caseOneScales γ ι i b m) ≤
          (C_gaussianDominationCombinedDistance : WithTop ℕ) *
            ((geometricDelta γ + ι.1.1.natAbs + aux_natPairWeight m : ℕ) : WithTop ℕ)) := by
  refine ⟨caseOneB_card, ?_, ?_⟩
  · intro b _ m r
    exact caseOneScales_spaced γ ι i b m r
  · intro b _ m
    exact caseOneScales_distance_bound γ ι i hpositive b m
end Auto
