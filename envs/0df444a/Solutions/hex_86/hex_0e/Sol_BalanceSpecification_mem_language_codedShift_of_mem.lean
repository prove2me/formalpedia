-- Prove2me | solution 1 for BalanceSpecification.mem_language_codedShift_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:23:52.8394+00:00
-- url     : https://prove2.me/submissions/28244c42-67ee-4d69-8a7a-cafa74447a22

module
public import Definitions.hex_b9.hex_07.Def_BalanceSpecificaton_Coded
public import Definitions.hex_cb.hex_6f.Def_BalanceSpecificaton_Forbidden
public import Mathlib.Tactic
public import Definitions.hex_c9.hex_b1.Def_BalanceSpecificaton_CodedLanguage
public import Theorems.hex_bc.hex_99.Thm_BalanceSpecification_mem_language_codedShift_of_mem_generatedWords
public import Theorems.hex_3a.hex_d5.Thm_BalanceSpecification_mem_generatedWords_of_mem


set_option autoImplicit true
@[expose] public section
public section
open BalanceSpecification
variable {A : Type*}
namespace BalanceSpecification
theorem _root_.solution [TopologicalSpace A]
    {C : Set (Word A)} (hC : ∃ q ∈ C, 0 < q.length)
    {w : Word A} (hw : w ∈ C) : w ∈ language (codedShift C) :=
  mem_language_codedShift_of_mem_generatedWords hC (mem_generatedWords_of_mem hw)
end BalanceSpecification
