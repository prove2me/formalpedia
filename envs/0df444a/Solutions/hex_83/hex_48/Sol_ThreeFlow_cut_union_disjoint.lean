-- Prove2me | solution 1 for ThreeFlow.cut_union_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:37:44.489359+00:00
-- url     : https://prove2.me/submissions/07d7d02f-9def-4d49-8696-4dfdd8c4512a

module
public import Definitions.hex_7c.hex_47.Def_ThreeFlowLib_ThreeFlowAbsorb
public import Definitions.hex_a3.hex_b7.Def_ThreeFlowLib_ThreeFlowCount
public import Theorems.hex_e8.hex_2c.Thm_ThreeFlow_cut_empty
public import Theorems.hex_b5.hex_5d.Thm_ThreeFlow_Ends_symm
public import Theorems.hex_72.hex_22.Thm_ThreeFlow_cut_card_submod


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution (M : MG V E) {X Y : Finset V} (h : Disjoint X Y) :
    (M.cut (X ∪ Y)).card + 2 * ebtw M X Y = (M.cut X).card + (M.cut Y).card := by
  have := cut_card_submod M X Y
  rw [disjoint_iff_inter_eq_empty.mp h, cut_empty, sdiff_eq_self_of_disjoint h,
    sdiff_eq_self_of_disjoint h.symm] at this
  omega
end ThreeFlow
