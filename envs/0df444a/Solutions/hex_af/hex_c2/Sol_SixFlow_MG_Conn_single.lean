-- Prove2me | solution 1 for SixFlow.MG.Conn.single
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:59:35.668362+00:00
-- url     : https://prove2.me/submissions/0ec89c4b-8513-4949-870e-5185307a9b20

module
public import Mathlib
public import Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG
public import Theorems.hex_87.hex_21.Thm_SixFlow_MG_mem_ins
public import Theorems.hex_07.hex_be.Thm_SixFlow_MG_reachable_of_mem

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.MG
variable {V E : Type*} [Fintype V] {A : Type*} [AddCommGroup A] (M : MG V E)
variable {M}
namespace SixFlow.MG
namespace Conn
theorem _root_.solution {e : E} (he : e ∈ M.act) : M.Conn {e} {M.src e, M.tgt e} := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [mem_singleton] at hx
    subst hx
    exact mem_ins.mpr ⟨he, by simp, by simp⟩
  · have h := reachable_of_mem (M := M) (mem_singleton_self e)
    intro a ha b hb
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact h
    · exact h.symm
    · rfl
end Conn
end SixFlow.MG
