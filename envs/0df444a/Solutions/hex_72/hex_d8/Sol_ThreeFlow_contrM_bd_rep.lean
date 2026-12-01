-- Prove2me | solution 1 for ThreeFlow.contrM_bd_rep
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:11:56.08401+00:00
-- url     : https://prove2.me/submissions/46105659-39a3-42f6-919b-f2b4017fd7cc

module
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
public import Theorems.hex_8e.hex_15.Thm_SixFlow_MG_sum_bd_set


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
variable (M : MG V E) {A : Finset V} {a : V}
namespace ThreeFlow
theorem _root_.solution (ha : a ∈ A) (g : E → ZMod 3) :
    (contrM M A a).bd g a = ∑ v ∈ A, M.bd g v := by
  rw [MG.sum_bd_set]
  simp only [MG.bd, contrM]
  rw [sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases hs : M.src e ∈ A <;> by_cases ht : M.tgt e ∈ A
  · simp [Inside, hs, ht]
  · have : M.tgt e ≠ a := fun h => ht (h ▸ ha)
    simp [Inside, hs, ht, this]
  · have : M.src e ≠ a := fun h => hs (h ▸ ha)
    simp [Inside, hs, ht, this]
  · have h1 : M.src e ≠ a := fun h => hs (h ▸ ha)
    have h2 : M.tgt e ≠ a := fun h => ht (h ▸ ha)
    simp [Inside, hs, ht, h1, h2]
end ThreeFlow
