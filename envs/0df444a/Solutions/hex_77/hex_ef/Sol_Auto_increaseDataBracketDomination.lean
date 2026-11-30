-- Prove2me | solution 1 for Auto.increaseDataBracketDomination
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:55:29.336243+00:00
-- url     : https://prove2.me/submissions/4b23075b-e34b-43da-bf8a-c128ebdc505e

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_11.hex_6e.Thm_Auto_aux_reductionBracket_zero_majorant
public import Theorems.hex_3c.hex_30.Thm_Auto_aux_reductionBracket_positive_majorant
public import Theorems.hex_1f.hex_89.Thm_Auto_aux_reductionBracketWitness_of_analytic

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (D : ReductionData)
    (h : ℕ) :
    Nonempty (aux_ReductionBracketDominationWitness (n := n) D h) := by
  apply aux_reductionBracketWitness_of_analytic D h
  intro j v
  by_cases hzero : h = 0
  · subst h
    simpa using aux_reductionBracket_zero_majorant hn D j v
  · have hh : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr hzero
    exact aux_reductionBracket_positive_majorant hn D h hh j v
end Auto
