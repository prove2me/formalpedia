-- Prove2me | solution 1 for ThreeFlow.cut_card_insert
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:05:34.21762+00:00
-- url     : https://prove2.me/submissions/0ac2a2ac-c34a-4a28-882e-38ef253d8d8f

module
public import Definitions.hex_cb.hex_e2.Def_ThreeFlowLib_ThreeFlowInst
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Theorems.hex_72.hex_22.Thm_ThreeFlow_cut_card_submod
public import Theorems.hex_fb.hex_83.Thm_SixFlow_MG_mem_cut


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution (M : MG V E) (Y : Finset V) {x : V} (hx : x ∉ Y) :
    (M.cut (insert x Y)).card + 2 * ebtw M {x} Y = (M.cut {x}).card + (M.cut Y).card := by
  have h := cut_card_submod M {x} Y
  have h1 : ({x} : Finset V) ∩ Y = ∅ := by
    ext v
    simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]
    rintro rfl
    exact hx
  have h2 : ({x} : Finset V) ∪ Y = insert x Y := by
    ext v
    simp
  have h3 : ({x} : Finset V) \ Y = {x} := by
    ext v
    simp only [mem_sdiff, mem_singleton, and_iff_left_iff_imp]
    rintro rfl
    exact hx
  have h4 : Y \ {x} = Y := by
    ext v
    simp only [mem_sdiff, mem_singleton, and_iff_left_iff_imp]
    rintro hv rfl
    exact hx hv
  have h0 : (M.cut ∅).card = 0 := by
    rw [card_eq_zero]
    ext e
    simp [MG.mem_cut]
  rw [h1, h2, h3, h4, h0, zero_add] at h
  omega
end ThreeFlow
