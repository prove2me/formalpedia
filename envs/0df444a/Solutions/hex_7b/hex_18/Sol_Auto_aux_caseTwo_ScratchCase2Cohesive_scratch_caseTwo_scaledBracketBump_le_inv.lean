-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_scaledBracketBump_le_inv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:07:43.866691+00:00
-- url     : https://prove2.me/submissions/acf88dbf-4404-411e-ab73-9bff80636e53

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_4c.hex_93.Thm_Auto_aux_caseTwo_scratch_scaledBracketBump_nat_eq_real
public import Theorems.hex_91.hex_1a.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_scaledBracketBumpReal_le_inv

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
    (N : ℕ) (s x : ℝ) (hs : 0 < s) : scaledBracketBump N s x ≤ s⁻¹ := by
  have h := scratch_caseTwo_scaledBracketBumpReal_le_inv (N : ℝ) s x
    (Nat.cast_nonneg N) hs
  simpa [aux_caseTwo.scratch_scaledBracketBump_nat_eq_real] using h
end Auto.aux_caseTwo.ScratchCase2Cohesive
