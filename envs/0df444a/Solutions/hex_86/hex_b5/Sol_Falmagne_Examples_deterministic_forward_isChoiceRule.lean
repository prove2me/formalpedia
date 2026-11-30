-- Prove2me | solution 1 for Falmagne.Examples.deterministic_forward_isChoiceRule
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T02:31:10.896082+00:00
-- url     : https://prove2.me/submissions/0c35f606-cf38-4375-b589-91b77f81b0ab

module
public import Definitions.hex_5f.hex_ad.Def_EconomicsNextProof_Conservation
public import Definitions.hex_89.hex_55.Def_EconomicsNextProof_Representation
public import Definitions.hex_44.hex_e9.Def_EconomicsNextProof_Falmagne
public import Definitions.hex_ac.hex_36.Def_EconomicsNextProof_Examples
public import Theorems.hex_07.hex_00.Thm_Falmagne_Examples_forwardRanking_isRanking
public import Theorems.hex_fc.hex_6f.Thm_Falmagne_rankingChoice_eq_zero_of_not_mem
public import Theorems.hex_c4.hex_f5.Thm_Falmagne_rankingChoice_nonneg
public import Theorems.hex_46.hex_b4.Thm_Falmagne_sum_rankingChoice


set_option autoImplicit true
@[expose] public section
public section
open Falmagne Falmagne.Examples
open Finset EconomicsNextProof
namespace Falmagne.Examples
theorem _root_.solution : IsChoiceRule (rankingChoice forwardRanking) := by
  refine ⟨rankingChoice_nonneg forwardRanking, ?_, ?_⟩
  · intro A x hx
    exact rankingChoice_eq_zero_of_not_mem hx
  · intro A hA
    exact sum_rankingChoice forwardRanking_isRanking hA
end Falmagne.Examples
