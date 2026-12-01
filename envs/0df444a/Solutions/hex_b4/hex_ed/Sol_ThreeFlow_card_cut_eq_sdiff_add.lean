-- Prove2me | solution 1 for ThreeFlow.card_cut_eq_sdiff_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:04:17.195546+00:00
-- url     : https://prove2.me/submissions/a95dd3cd-1522-4ef7-9d9d-e2cea44f5aeb

module
public import Definitions.hex_cb.hex_e2.Def_ThreeFlowLib_ThreeFlowInst
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Theorems.hex_eb.hex_4e.Thm_ThreeFlow_mem_cut_iff_crosses

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution (M : MG V E) (A : Finset V) (F : Finset E) :
    (M.cut A).card = ((M.cut A) \ F).card + ∑ e ∈ F, chi M A e := by
  have h1 : ∑ e ∈ F, chi M A e = (F.filter (fun e => e ∈ M.cut A)).card := by
    rw [card_filter]
    refine sum_congr rfl fun e _ => ?_
    simp only [chi, mem_cut_iff_crosses]
  rw [h1, ← card_union_of_disjoint]
  · congr 1
    ext e
    simp only [mem_union, mem_sdiff, mem_filter]
    tauto
  · rw [disjoint_left]
    intro e he he'
    exact (mem_sdiff.mp he).2 (mem_filter.mp he').1
end ThreeFlow
