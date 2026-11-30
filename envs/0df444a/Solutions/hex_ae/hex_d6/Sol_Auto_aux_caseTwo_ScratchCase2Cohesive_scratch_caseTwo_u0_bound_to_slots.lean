-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_u0_bound_to_slots
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:30:47.570918+00:00
-- url     : https://prove2.me/submissions/67f91ab3-5c04-4751-ac48-f47107a914b7

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_6f.hex_65.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_u0_output_le_slots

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
    (j : ℤ) (v : RealPlane) (hqu : q.2 = 0)
    (I A r : ℝ) (hA : 0 ≤ A) (hr : 0 ≤ r)
    (hmain : I ≤ 9 * A * r * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 *
      (scaledBracketBump 2 (q.1 0 j) v.1 *
          scaledBracketBump 2 (max (lam j) (q.1 1 j)) v.2 +
        scaledBracketBump 2 (lam j) v.1 *
          scaledBracketBump 2 (max (q.1 0 j) (q.1 1 j)) v.2 +
        scaledBracketBump 2 (lam j) ((v.1 + v.2) / Real.sqrt 2) *
          scaledBracketBump 2 (max (q.1 0 j) (q.1 1 j))
            ((v.1 - v.2) / Real.sqrt 2))) :
    I ≤ 9 * A * r * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 *
      ∑ s : Fin 5, scratch_caseTwoSlotTerm lam q j v s := by
  have hslots := scratch_caseTwo_u0_output_le_slots lam hlam q hq j v hqu
  have htri : 0 ≤ C_bumpTriangle 1 1 2 2 := by
    norm_num [C_bumpTriangle, C_bumpTriangleTilde, Real.rpow_natCast]
  have htwo : 0 ≤ C_twoBumpEstimate 2 2 := by
    norm_num [C_twoBumpEstimate]
  have hcoef : 0 ≤ 9 * A * r * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA) hr) htri) htwo
  exact hmain.trans (mul_le_mul_of_nonneg_left hslots hcoef)
end Auto.aux_caseTwo.ScratchCase2Cohesive
