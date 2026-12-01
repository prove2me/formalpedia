-- Prove2me | solution 1 for SixFlow.MG.Ev.union
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:58:35.947588+00:00
-- url     : https://prove2.me/submissions/799edcc6-f153-4921-9600-ec92277c4ddd

module
public import Mathlib
public import Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG
public import Theorems.hex_89.hex_ef.Thm_SixFlow_MG_bd_add
public import Theorems.hex_6e.hex_32.Thm_SixFlow_MG_ind_union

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
namespace Ev
theorem _root_.solution {F G : Finset E} (hF : M.Ev F) (hG : M.Ev G) (h : Disjoint F G) :
    M.Ev (F ∪ G) := by
  unfold Ev at *
  rw [ind_union h, bd_add, hF, hG, add_zero]
end Ev
end SixFlow.MG
