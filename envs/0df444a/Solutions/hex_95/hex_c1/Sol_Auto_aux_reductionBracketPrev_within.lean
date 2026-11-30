-- Prove2me | solution 1 for Auto.aux_reductionBracketPrev_within
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:46:10.228312+00:00
-- url     : https://prove2.me/submissions/c47c2ff7-f342-43c5-8392-1912dff5e10f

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
theorem _root_.solution (D : ReductionData) :
    WithinSequenceDistance D.a (aux_reductionBracketPrev D) 1 := by
  intro j
  constructor
  · simp [aux_reductionBracketPrev]
  · change D.a (j - 1) ≤ D.a (j + 1)
    exact aux_spacedSequence_monotone D.a_spaced (by omega)
end Auto
