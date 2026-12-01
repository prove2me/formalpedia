-- Prove2me | solution 1 for ThreeFlow.PairData.bd_liftVal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:26:06.720493+00:00
-- url     : https://prove2.me/submissions/6bc6ff6b-5f09-4467-9d62-c274d2009ea5

module
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Theorems.hex_f6.hex_c3.Thm_ThreeFlow_agreeOff_liftPair
public import Theorems.hex_72.hex_ad.Thm_ThreeFlow_kappa_lift_q
public import Theorems.hex_6f.hex_e5.Thm_ThreeFlow_PairData_kappa_identity
public import Theorems.hex_29.hex_42.Thm_SixFlow_MG_bd_congr
public import Theorems.hex_96.hex_fa.Thm_ThreeFlow_bd_modify
public import Theorems.hex_42.hex_f5.Thm_ThreeFlow_kappa_congr_val


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
variable {M : MG V E} {u a b : V} {p q : E}
namespace ThreeFlow
namespace PairData
theorem _root_.solution (h : PairData M u p q a b) (f' : E → ZMod 3) :
    M.bd (liftVal M u p q b f') = (liftPair M u p q b).bd f' := by
  funext v
  have hm := bd_modify (agreeOff_liftPair M u p q b) (liftVal M u p q b f') v
  rw [sum_pair h.hpq, sum_pair h.hpq, kappa_lift_q, add_zero, h.kappa_identity,
    kappa_congr_val (M := liftPair M u p q b) (v := v)
      (show liftVal M u p q b f' p = f' p from Function.update_of_ne h.hpq _ _)] at hm
  have hc : (liftPair M u p q b).bd (liftVal M u p q b f') v = (liftPair M u p q b).bd f' v := by
    refine congrFun (MG.bd_congr fun e he => ?_) v
    exact Function.update_of_ne (ne_of_mem_erase (show e ∈ M.act.erase q from he)) _ _
  rw [hc] at hm
  linear_combination -hm
end PairData
end ThreeFlow
