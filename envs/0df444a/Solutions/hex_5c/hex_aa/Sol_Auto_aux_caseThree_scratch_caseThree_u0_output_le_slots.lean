-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThree_u0_output_le_slots
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:33:52.856284+00:00
-- url     : https://prove2.me/submissions/0a795ced-7b13-4172-b70c-d54dd3597292

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_0a.hex_ec.Thm_Auto_aux_caseTwo_scratch_scaledBracketBump_neg
public import Theorems.hex_54.hex_7e.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_scratch_scaledBracketBump_neg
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
    (j : ℤ) (v : RealPlane) (hqu : q.2 = 0) :
    scaledBracketBump 2 (q.1 0 j) v.1 *
        scaledBracketBump 2 (max (lam j) (q.1 1 j)) v.2 +
      scaledBracketBump 2 (lam j) v.1 *
        scaledBracketBump 2 (max (q.1 0 j) (q.1 1 j)) v.2 +
      scaledBracketBump 2 (lam j) ((v.1 + v.2) / Real.sqrt 2) *
        scaledBracketBump 2 (max (q.1 0 j) (q.1 1 j))
          ((v.1 - v.2) / Real.sqrt 2) ≤
      ∑ r : Fin 3, scratch_caseThreeSlotTerm lam q j v r := by
  have h0 := scratch_caseThreeSlotTerm_nonneg lam hlam q hq j v 0
  have h1 := scratch_caseThreeSlotTerm_nonneg lam hlam q hq j v 1
  have h2 := scratch_caseThreeSlotTerm_nonneg lam hlam q hq j v 2
  have hW0 : W (0 : Fin 2) v = v := by simp [W]
  have hW1second : (W (1 : Fin 2) v).2 = -((v.1 - v.2) / Real.sqrt 2) := by
    simp [W]
    ring
  have hW1first : (W (1 : Fin 2) v).1 = (v.1 + v.2) / Real.sqrt 2 := by
    simp [W]
  have hterms :
      scratch_caseThreeSlotTerm lam q j v 0 =
        scaledBracketBump 2 (q.1 0 j) v.1 *
          scaledBracketBump 2 (max (lam j) (q.1 1 j)) v.2 ∧
      scratch_caseThreeSlotTerm lam q j v 1 =
        scaledBracketBump 2 (lam j) v.1 *
          scaledBracketBump 2 (max (q.1 0 j) (q.1 1 j)) v.2 ∧
      scratch_caseThreeSlotTerm lam q j v 2 =
        scaledBracketBump 2 (lam j) ((v.1 + v.2) / Real.sqrt 2) *
          scaledBracketBump 2 (max (q.1 0 j) (q.1 1 j))
            ((v.1 - v.2) / Real.sqrt 2) := by
    constructor
    · simp [scratch_caseThreeSlotTerm, scratch_caseThreeExactSlotOf, hqu,
        scratch_caseThreeLambdaMaxSecondScale, aux_kernelBracketProduct,
        aux_sequencePairOf, hW0]
    constructor
    · simp [scratch_caseThreeSlotTerm, scratch_caseThreeExactSlotOf, hqu,
        scratch_caseThreeMaxScale, aux_kernelBracketProduct, aux_sequencePairOf, hW0]
    · simp [scratch_caseThreeSlotTerm, scratch_caseThreeExactSlotOf, hqu,
        scratch_caseThreeMaxScale, aux_kernelBracketProduct, aux_sequencePairOf,
        hW1first, hW1second,
        aux_caseTwo.ScratchCase2Fourier.scratch_scaledBracketBump_neg]
  rw [scratch_caseThree_sum_fin3]
  rw [← hterms.1, ← hterms.2.1, ← hterms.2.2]
end Auto.aux_caseThree
