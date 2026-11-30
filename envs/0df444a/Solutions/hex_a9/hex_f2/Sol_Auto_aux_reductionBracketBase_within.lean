-- Prove2me | solution 1 for Auto.aux_reductionBracketBase_within
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:46:12.546304+00:00
-- url     : https://prove2.me/submissions/2f231be6-591c-4a3d-9d27-5b2db68f7fd6

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_93.hex_be.Thm_Auto_aux_spacedSequence_monotone


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (D : ReductionData) (k : ℕ) :
    WithinSequenceDistance D.a D.a k := by
  intro j
  constructor <;> exact aux_spacedSequence_monotone D.a_spaced (by omega)
end Auto
