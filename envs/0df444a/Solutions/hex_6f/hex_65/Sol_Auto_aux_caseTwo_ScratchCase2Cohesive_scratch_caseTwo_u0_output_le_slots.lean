-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_u0_output_le_slots
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:29:14.420137+00:00
-- url     : https://prove2.me/submissions/05296a02-58bb-4f71-be81-516878c1ba05

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_0a.hex_ec.Thm_Auto_aux_caseTwo_scratch_scaledBracketBump_neg
public import Theorems.hex_54.hex_7e.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_scratch_scaledBracketBump_neg
public import Theorems.hex_89.hex_fd.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwoSlotTerm_nonneg
public import Theorems.hex_15.hex_75.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_sum_fin5

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Cohesive
open ScratchCase2Witness
namespace Auto.aux_caseTwo.ScratchCase2Cohesive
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
      ∑ r : Fin 5, scratch_caseTwoSlotTerm lam q j v r := by
  have h0 := scratch_caseTwoSlotTerm_nonneg lam hlam q hq j v 0
  have h1 := scratch_caseTwoSlotTerm_nonneg lam hlam q hq j v 1
  have h2 := scratch_caseTwoSlotTerm_nonneg lam hlam q hq j v 2
  have h3 := scratch_caseTwoSlotTerm_nonneg lam hlam q hq j v 3
  have h4 := scratch_caseTwoSlotTerm_nonneg lam hlam q hq j v 4
  have hW0 : W (0 : Fin 2) v = v := by simp [W]
  have hW1second : (W (1 : Fin 2) v).2 = -((v.1 - v.2) / Real.sqrt 2) := by
    simp [W]
    ring
  have hW1first : (W (1 : Fin 2) v).1 = (v.1 + v.2) / Real.sqrt 2 := by simp [W]
  have hterms :
      scratch_caseTwoSlotTerm lam q j v 0 =
        scaledBracketBump 2 (q.1 0 j) v.1 *
          scaledBracketBump 2 (max (lam j) (q.1 1 j)) v.2 ∧
      scratch_caseTwoSlotTerm lam q j v 1 =
        scaledBracketBump 2 (lam j) v.1 *
          scaledBracketBump 2 (max (q.1 0 j) (q.1 1 j)) v.2 ∧
      scratch_caseTwoSlotTerm lam q j v 2 =
        scaledBracketBump 2 (lam j) ((v.1 + v.2) / Real.sqrt 2) *
          scaledBracketBump 2 (max (q.1 0 j) (q.1 1 j))
            ((v.1 - v.2) / Real.sqrt 2) := by
    constructor
    · simp [scratch_caseTwoSlotTerm, ScratchCase2Witness.caseTwoExactSlotOf, hqu,
        ScratchCase2Witness.caseTwoLambdaMaxScale,
        aux_kernelBracketProduct, aux_sequencePairOf, hW0]
    constructor
    · simp [scratch_caseTwoSlotTerm, ScratchCase2Witness.caseTwoExactSlotOf, hqu,
        ScratchCase2Witness.caseTwoMaxScale,
        aux_kernelBracketProduct, aux_sequencePairOf, hW0]
    · simp [scratch_caseTwoSlotTerm, ScratchCase2Witness.caseTwoExactSlotOf, hqu,
        ScratchCase2Witness.caseTwoMaxScale,
        aux_kernelBracketProduct, aux_sequencePairOf, hW1first, hW1second,
        aux_caseTwo.scratch_scaledBracketBump_neg]
  rw [scratch_caseTwo_sum_fin5]
  rw [← hterms.1, ← hterms.2.1, ← hterms.2.2]
  nlinarith
end Auto.aux_caseTwo.ScratchCase2Cohesive
