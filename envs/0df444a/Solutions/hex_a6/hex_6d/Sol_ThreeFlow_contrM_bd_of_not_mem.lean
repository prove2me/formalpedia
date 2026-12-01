-- Prove2me | solution 1 for ThreeFlow.contrM_bd_of_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:11:27.947616+00:00
-- url     : https://prove2.me/submissions/10fcb5c9-e2d3-41cf-b163-ad3fcca419d0

module
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract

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
theorem _root_.solution (ha : a ∈ A) (g : E → ZMod 3) {v : V} (hv : v ∉ A) :
    (contrM M A a).bd g v = M.bd g v := by
  have hav : a ≠ v := fun h => hv (h ▸ ha)
  simp only [MG.bd, contrM]
  rw [sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases hin : Inside M A e
  · obtain ⟨h1, h2⟩ := hin
    have h1' : M.src e ≠ v := fun h => hv (h ▸ h1)
    have h2' : M.tgt e ≠ v := fun h => hv (h ▸ h2)
    simp [Inside, h1, h2, h1', h2']
  · simp only [hin, not_false_eq_true, if_true]
    by_cases hs : M.src e ∈ A <;> by_cases ht : M.tgt e ∈ A
    · simp only [hs, ht, if_true, hav, if_false]
      have h1' : M.src e ≠ v := fun h => hv (h ▸ hs)
      have h2' : M.tgt e ≠ v := fun h => hv (h ▸ ht)
      simp [h1', h2']
    · have h1' : M.src e ≠ v := fun h => hv (h ▸ hs)
      simp [hs, ht, hav, h1']
    · have h2' : M.tgt e ≠ v := fun h => hv (h ▸ ht)
      simp [hs, ht, hav, h2']
    · simp [hs, ht]
end ThreeFlow
