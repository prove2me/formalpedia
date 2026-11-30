-- Prove2me | solution 1 for BalanceSpecification.rightBalanced_of_hasVariableSpecification
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:18:37.653727+00:00
-- url     : https://prove2.me/submissions/02a1660b-6cfb-4f52-afe6-5b1a370cb37c

module
public import Definitions.hex_19.hex_58.Def_BalanceSpecificaton_CountBounds
public import Definitions.hex_2c.hex_74.Def_BalanceSpecificaton_LanguageProperties
public import Mathlib.Tactic
public import Definitions.hex_3a.hex_24.Def_BalanceSpecificaton_Specification
public import Theorems.hex_b2.hex_86.Thm_BalanceSpecification_rightBalanced_of_bounded_bridges
public import Theorems.hex_f3.hex_3e.Thm_BalanceSpecification_language_factorial
public import Theorems.hex_cf.hex_78.Thm_BalanceSpecification_wordCount_pos_of_nonempty


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open BalanceSpecification
variable {A : Type*} [Fintype A] {L : Set (Word A)}
namespace BalanceSpecification
theorem _root_.solution [TopologicalSpace A]
    {X : ShiftSpace A} (hX : X.carrier.Nonempty)
    (h : HasVariableSpecification X) : RightBalanced (language X) := by
  obtain ⟨N, hN⟩ := h
  apply rightBalanced_of_bounded_bridges (language_factorial X)
    (wordCount_pos_of_nonempty hX) (N := N)
  intro u hu v hv
  obtain ⟨w, _, hwN, huw⟩ := hN u hu v hv
  exact ⟨w, hwN, huw⟩
end BalanceSpecification
