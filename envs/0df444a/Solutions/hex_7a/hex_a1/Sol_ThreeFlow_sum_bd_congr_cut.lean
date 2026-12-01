-- Prove2me | solution 1 for ThreeFlow.sum_bd_congr_cut
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:13:32.345013+00:00
-- url     : https://prove2.me/submissions/9b56ee2d-1d52-4b88-ad54-9340546dddb4

module
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
public import Definitions.hex_41.hex_1e.Def_ThreeFlowLib_ThreeFlowSplit
public import Theorems.hex_b4.hex_2c.Thm_SixFlow_MG_sum_bd_set_cut


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution (M : MG V E) {f g : E → ZMod 3} {A : Finset V}
    (h : ∀ e ∈ M.cut A, f e = g e) : ∑ v ∈ A, M.bd f v = ∑ v ∈ A, M.bd g v := by
  rw [MG.sum_bd_set_cut, MG.sum_bd_set_cut]
  exact sum_congr rfl fun e he => by rw [h e he]
end ThreeFlow
