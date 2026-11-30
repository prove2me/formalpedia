-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThree_witness_of_side_conditions
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:13:23.802679+00:00
-- url     : https://prove2.me/submissions/daa2d0ca-cce8-4a76-955e-0bac9a879594

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_4c.hex_c8.Thm_Auto_aux_finite_dyadic_gaussian_series
public import Theorems.hex_41.hex_de.Thm_Auto_aux_caseThree_scratch_caseThreeLambdaMinus_spaced
public import Theorems.hex_b9.hex_4d.Thm_Auto_aux_caseThree_scratch_caseThreeLambdaPlus_spaced
public import Theorems.hex_69.hex_1f.Thm_Auto_aux_caseThree_scratch_caseThreeSlotNat_spaced
public import Theorems.hex_99.hex_2d.Thm_Auto_aux_caseThree_scratch_caseThree_estimate_from_side_conditions

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
open scoped BigOperators ENNReal Real FourierTransform
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
namespace Auto.aux_caseThree
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (hzero : ι.1.1 = 0)
    (hcard : scratch_caseThreeB.card ≤ C_gaussianDominationCombinedCard)
    (hscales : ∀ b ∈ scratch_caseThreeB, ∀ m : Fin 2 → ℕ, ∀ r : Fin 2,
      SpacedSequence
        (scratch_caseThreeScales γ i (scratch_caseThreeLambdaMinus γ ι i)
          (scratch_caseThreeLambdaPlus γ ι i) b m r))
    (hdistance : ∀ b ∈ scratch_caseThreeB, ∀ m : Fin 2 → ℕ,
      sequencePairDistance
        (scratch_caseThreeScales γ i (scratch_caseThreeLambdaMinus γ ι i)
          (scratch_caseThreeLambdaPlus γ ι i) b m) ≤
        (C_gaussianDominationCombinedDistance : WithTop ℕ) *
          ((geometricDelta γ + ι.1.1.natAbs + aux_natPairWeight m : ℕ) : WithTop ℕ)) :
    aux_GaussianDominationConclusion γ hkn i ι C_gaussDominationCase3 := by
  classical
  let lamMinus : ℤ → ℝ := scratch_caseThreeLambdaMinus γ ι i
  let lamPlus : ℤ → ℝ := scratch_caseThreeLambdaPlus γ ι i
  have hminus : SpacedSequence lamMinus := by
    simpa [lamMinus] using scratch_caseThreeLambdaMinus_spaced γ ι i
  have hplus : SpacedSequence lamPlus := by
    simpa [lamPlus] using scratch_caseThreeLambdaPlus_spaced γ ι i
  have hbaseScales : ∀ b ∈ scratch_caseThreeB, ∀ r : Fin 2,
      SpacedSequence ((scratch_caseThreeSlotNat γ i lamMinus lamPlus b).1 r) := by
    intro b hb r
    exact scratch_caseThreeSlotNat_spaced γ i lamMinus lamPlus hminus hplus b r
  have htail := aux_finite_dyadic_gaussian_series scratch_caseThreeB
    (fun b => (scratch_caseThreeSlotNat γ i lamMinus lamPlus b).1) hbaseScales
    (scratch_caseThreeOrientation γ i lamMinus lamPlus)
    (scratch_caseThreeScales γ i lamMinus lamPlus) (by
      intro b hb m r k
      rfl)
  refine ⟨{
    B := scratch_caseThreeB
    card_le := hcard
    orientation := scratch_caseThreeOrientation γ i lamMinus lamPlus
    scales := scratch_caseThreeScales γ i lamMinus lamPlus
    scales_in_A := by
      intro b hb m r
      simpa [lamMinus, lamPlus] using hscales b hb m r
    distance_bound := by
      intro b hb m
      simpa [lamMinus, lamPlus] using hdistance b hb m
    estimate := ?_
    series_summable := htail.1
    series_integrable := htail.2
  }⟩
  intro j v
  simpa [lamMinus, lamPlus] using
    scratch_caseThree_estimate_from_side_conditions γ hkn ι i hzero hscales j v
end Auto.aux_caseThree
