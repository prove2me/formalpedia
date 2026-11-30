-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThree_u1_output_le_slots
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:34:31.967363+00:00
-- url     : https://prove2.me/submissions/205936f3-c415-4d01-a0ea-8fea99a68e54

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_0e.hex_75.Thm_Auto_aux_caseThree_scratch_caseThreeSlotTerm_nonneg
public import Theorems.hex_7f.hex_9e.Thm_Auto_aux_caseThree_scratch_caseThree_sum_fin3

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
theorem _root_.solution
    (lam : ℤ → ℝ) (hlam : SpacedSequence lam) (q : SequencePair × Fin 2)
    (hq : ∀ s : Fin 2, SpacedSequence (q.1 s))
    (j : ℤ) (v : RealPlane) (hqu : q.2 = 1) :
    scaledBracketBump 2 (max (lam j) (q.1 0 j)) (W 1 v).1 *
        scaledBracketBump 2 (q.1 1 j) (W 1 v).2 ≤
      ∑ r : Fin 3, scratch_caseThreeSlotTerm lam q j v r := by
  have h0 := scratch_caseThreeSlotTerm_nonneg lam hlam q hq j v 0
  have h1 := scratch_caseThreeSlotTerm_nonneg lam hlam q hq j v 1
  have h2 := scratch_caseThreeSlotTerm_nonneg lam hlam q hq j v 2
  have hne : q.2 ≠ 0 := by omega
  have hslot0 : scratch_caseThreeSlotTerm lam q j v 0 =
      scaledBracketBump 2 (max (lam j) (q.1 0 j)) (W 1 v).1 *
        scaledBracketBump 2 (q.1 1 j) (W 1 v).2 := by
    simp [scratch_caseThreeSlotTerm, scratch_caseThreeExactSlotOf, hne,
      scratch_caseThreeLambdaMaxFirstScale, aux_kernelBracketProduct,
      aux_sequencePairOf]
  rw [scratch_caseThree_sum_fin3, ← hslot0]
  nlinarith
end Auto.aux_caseThree
