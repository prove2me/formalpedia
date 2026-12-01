-- Prove2me | solution 1 for ThreeFlow.PairData.bd_lift_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:31:38.547155+00:00
-- url     : https://prove2.me/submissions/39534718-dad9-449f-a7ce-3589cf9068a7

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_82.hex_e2.Thm_ThreeFlow_Ends_not_mem_cut
public import Theorems.hex_b9.hex_a3.Thm_ThreeFlow_PairData_bd_liftVal
public import Theorems.hex_35.hex_74.Thm_ThreeFlow_bd_congr_at
public import Theorems.hex_30.hex_b3.Thm_ThreeFlow_liftVal_of_ne


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
variable {M : MG V E} {u a b x y : V} {p q e : E}
namespace ThreeFlow
namespace PairData
theorem _root_.solution (h : PairData M u p q a b) (f : E → ZMod 3) {v : V} (hvu : v ≠ u)
    (hvb : v ≠ b) : (liftPair M u p q b).bd f v = M.bd f v := by
  rw [← h.bd_liftVal f]
  refine bd_congr_at M fun e he => liftVal_of_ne ?_
  rintro rfl
  exact h.hq.not_mem_cut hvu hvb he
end PairData
end ThreeFlow
