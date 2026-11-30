-- Prove2me | solution 1 for Auto.aux_reductionSequenceDistance_self_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:55:25.283671+00:00
-- url     : https://prove2.me/submissions/81600ded-6847-4389-b152-8a30e589a266

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_48.hex_f0.Thm_Auto_aux_sequenceDistance_le_of_within


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (a : ℤ → ℝ) :
    SequenceDistance a a = 0 := by
  apply le_antisymm
  · apply aux_sequenceDistance_le_of_within
    intro j
    simp
  · exact bot_le
end Auto
