-- Prove2me | solution 1 for ThreeFlow.contrM_act_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:11:57.264261+00:00
-- url     : https://prove2.me/submissions/40fa54a9-1f63-4284-ab4c-774572e9c405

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
theorem _root_.solution : (contrM M A a).act ⊆ M.act := filter_subset _ _
end ThreeFlow
