-- Prove2me | solution 1 for ThreeFlow.sum_univ_kappa
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:08:14.711236+00:00
-- url     : https://prove2.me/submissions/fa23d6b5-25e9-4b59-ab56-d24cff7e99a0

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Theorems.hex_d0.hex_5d.Thm_ThreeFlow_sum_kappa

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution (M : MG V E) (g : E → ZMod 3) (e : E) : ∑ v, kappa M g v e = 0 := by
  rw [sum_kappa]
  simp
end ThreeFlow
