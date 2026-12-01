-- Prove2me | solution 1 for ThreeFlow.mem_contrM_act
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:11:23.002865+00:00
-- url     : https://prove2.me/submissions/3811d1a3-a9f3-4e85-87f0-ec6f2d6524a5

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
theorem _root_.solution {e : E} : e ∈ (contrM M A a).act ↔ e ∈ M.act ∧ ¬ Inside M A e := by
  simp [contrM]
end ThreeFlow
