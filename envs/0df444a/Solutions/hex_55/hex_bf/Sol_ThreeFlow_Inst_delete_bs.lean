-- Prove2me | solution 1 for ThreeFlow.Inst.delete_bs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:09:47.298547+00:00
-- url     : https://prove2.me/submissions/d5bf7a03-0966-4620-a03a-c18112ba0f5a

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
namespace ThreeFlow.Inst
theorem _root_.solution (I : Inst V E) (e : E) (s : ZMod 3) (A : Finset V) :
    (I.delete e s).bs A = I.bs A - ∑ v ∈ A, kappa I.M (fun _ => s) v e := by
  simp [bs, delete, sum_sub_distrib]
end ThreeFlow.Inst
