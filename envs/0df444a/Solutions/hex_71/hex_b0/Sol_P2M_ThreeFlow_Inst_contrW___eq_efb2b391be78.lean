-- Prove2me | solution 1 for P2M_ThreeFlow_Inst_contrW___eq_efb2b391be78
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:12:12.041432+00:00
-- url     : https://prove2.me/submissions/9b75a1ac-e4f7-4b66-8bff-98256ecb4c17

module
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
attribute [local simp] ThreeFlow.Inst.contrW_z

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E} {A : Finset V} {a : V}
namespace ThreeFlow.Inst
theorem _root_.solution (ha : a ∈ A) (v : V) : (I.contrW A a).β v =
    (if v = a then I.bs A else 0) + (if v ∈ A then 0 else I.β v) := by
  simp only [contrW]
  by_cases hva : v = a
  · subst hva
    simp [ha]
  · simp [hva]
end ThreeFlow.Inst
