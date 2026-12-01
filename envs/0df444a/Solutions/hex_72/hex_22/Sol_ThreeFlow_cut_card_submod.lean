-- Prove2me | solution 1 for ThreeFlow.cut_card_submod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:04:38.418551+00:00
-- url     : https://prove2.me/submissions/a283293f-841a-49d8-846a-efca39cacecf

module
public import Definitions.hex_cb.hex_e2.Def_ThreeFlowLib_ThreeFlowInst
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Theorems.hex_f4.hex_61.Thm_ThreeFlow_card_cut_eq_sum

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution (M : MG V E) (X Y : Finset V) :
    (M.cut X).card + (M.cut Y).card =
      (M.cut (X ∩ Y)).card + (M.cut (X ∪ Y)).card + 2 * ebtw M (X \ Y) (Y \ X) := by
  rw [card_cut_eq_sum, card_cut_eq_sum, card_cut_eq_sum, card_cut_eq_sum, ebtw, card_filter,
    mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  simp only [mem_inter, mem_union, mem_sdiff]
  by_cases h1 : M.src e ∈ X <;> by_cases h2 : M.src e ∈ Y <;> by_cases h3 : M.tgt e ∈ X <;>
    by_cases h4 : M.tgt e ∈ Y <;> simp [h1, h2, h3, h4]
end ThreeFlow
