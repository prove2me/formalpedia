-- Prove2me | solution 1 for GraphBlocks.rtg_of_walk
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:36:40.044481+00:00
-- url     : https://prove2.me/submissions/e72bd3a2-be72-4e48-9d62-e1b69b1ef774

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_7c.hex_11.Thm_BrooksTheorem_Aux_mem_nb
public import Theorems.hex_6b.hex_f3.Thm_BrooksTheorem_Aux_restr_adj
attribute [local simp] BrooksTheorem.Aux.mem_nb
attribute [local simp] BrooksTheorem.Aux.restr_adj



set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
variable {G}
namespace GraphBlocks
theorem _root_.solution {U : Set V} {a b : V} (p : G.Walk a b) (hU : ∀ z ∈ p.support, z ∈ U) :
    ∀ y ∈ p.support, Relation.ReflTransGen (adjIn G U) y b := by
  induction p with
  | nil => intro y hy; rw [Walk.support_nil, List.mem_singleton] at hy; subst hy; exact .refl
  | cons h p ih =>
    intro y hy
    have hU' : ∀ z ∈ p.support, z ∈ U := fun z hz => hU z (by simp [hz])
    rw [Walk.support_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact .head ⟨hU _ (by simp), hU' _ p.start_mem_support, h⟩ (ih hU' _ p.start_mem_support)
    · exact ih hU' y hy
end GraphBlocks
