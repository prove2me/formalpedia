-- Prove2me | solution 1 for Auto.aux_reductionBracketMax_spaced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:45:53.805969+00:00
-- url     : https://prove2.me/submissions/60aef9fc-c9d7-48f9-9a6f-2c0f76d13bf6

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_64.hex_58.Thm_Auto_max_mem_A


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {a b : ℤ → ℝ}
    (ha : SpacedSequence a) (hb : SpacedSequence b) :
    SpacedSequence (aux_reductionBracketMax a b) := by
  exact max_mem_A ha hb
end Auto
