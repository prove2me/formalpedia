-- Prove2me | solution 1 for ThreeFlow.Inst.kappa_outVal_of_cut
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:37:00.324552+00:00
-- url     : https://prove2.me/submissions/3736849a-5cb7-4fe4-93d2-c22e7398afe0

module
public import Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip
public import Definitions.hex_7c.hex_47.Def_ThreeFlowLib_ThreeFlowAbsorb
public import Theorems.hex_b5.hex_5d.Thm_ThreeFlow_Ends_symm
public import Theorems.hex_23.hex_9e.Thm_ThreeFlow_Inst_outVal_spec
public import Theorems.hex_fe.hex_f6.Thm_ThreeFlow_ends_other


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E}
namespace ThreeFlow.Inst
theorem _root_.solution {M : MG V E} {x : V} {e : E} (h : e ∈ M.cut {x}) :
    kappa M (fun _ => outVal M x e) x e = -1 :=
  (outVal_spec (ends_other h).1 (Ne.symm (ends_other h).2)).2.1
end ThreeFlow.Inst
