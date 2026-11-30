-- Prove2me | solution 1 for Auto.aux_reductionBracketLambda_spaced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:45:20.850349+00:00
-- url     : https://prove2.me/submissions/9a514519-eb21-477b-b446-042c1ea90b28

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_9c.hex_a1.Thm_Auto_smul_mem_A


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (D : ReductionData) (h : ℕ) :
    SpacedSequence (aux_reductionBracketLambda D h) := by
  unfold aux_reductionBracketLambda
  exact smul_mem_A D.a_spaced (pow_pos (by norm_num) _)
end Auto
