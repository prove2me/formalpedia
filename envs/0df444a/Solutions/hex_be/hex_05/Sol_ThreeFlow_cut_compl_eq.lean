-- Prove2me | solution 1 for ThreeFlow.cut_compl_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:12:46.253234+00:00
-- url     : https://prove2.me/submissions/22d2085e-9a6a-4595-a5af-0f127dcd0f7c

module
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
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
theorem _root_.solution {M : MG V E} {S : Finset V} (hS : ∀ e ∈ M.act, M.src e ∈ S ∧ M.tgt e ∈ S)
    (A : Finset V) : M.cut (S \ A) = M.cut (A ∩ S) := by
  ext e
  rw [MG.mem_cut, MG.mem_cut]
  constructor
  · rintro ⟨he, h⟩
    refine ⟨he, ?_⟩
    have := hS e he
    simp only [mem_sdiff, mem_inter] at h ⊢
    tauto
  · rintro ⟨he, h⟩
    refine ⟨he, ?_⟩
    have := hS e he
    simp only [mem_sdiff, mem_inter] at h ⊢
    tauto
end ThreeFlow
