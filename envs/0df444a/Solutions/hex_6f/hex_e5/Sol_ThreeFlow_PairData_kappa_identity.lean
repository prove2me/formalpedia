-- Prove2me | solution 1 for ThreeFlow.PairData.kappa_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:25:11.284754+00:00
-- url     : https://prove2.me/submissions/5fbf7084-80f0-4f89-88a6-19d6220c1758

module
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Theorems.hex_b5.hex_5d.Thm_ThreeFlow_Ends_symm
public import Theorems.hex_a0.hex_11.Thm_ThreeFlow_Ends_kappa_other
public import Theorems.hex_1f.hex_b4.Thm_ThreeFlow_Ends_kappa_swap
public import Theorems.hex_8f.hex_de.Thm_ThreeFlow_Ends_kappa_one_sq
public import Theorems.hex_f4.hex_4e.Thm_ThreeFlow_PairData_ends_lift
public import Theorems.hex_b8.hex_79.Thm_ThreeFlow_PairData_kappa_lift_b
public import Theorems.hex_5f.hex_58.Thm_ThreeFlow_PairData_kappa_lift_a
public import Theorems.hex_26.hex_28.Thm_ThreeFlow_Inst_EdgeUV_kappa_other
public import Theorems.hex_42.hex_f5.Thm_ThreeFlow_kappa_congr_val
public import Theorems.hex_ca.hex_78.Thm_ThreeFlow_kappa_eq_mul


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
theorem _root_.solution (h : PairData M u p q a b) (f' : E → ZMod 3) (v : V) :
    kappa M (liftVal M u p q b f') v p + kappa M (liftVal M u p q b f') v q =
      kappa (liftPair M u p q b) f' v p := by
  set f := liftVal M u p q b f'
  have hfp : f p = f' p := Function.update_of_ne h.hpq _ _
  have hfq : f q = kappa M (fun _ => 1) b q * kappa (liftPair M u p q b) (fun _ => 1) b p * f' p :=
    Function.update_self _ _ _
  have hsq : kappa M (fun _ => 1) b q * kappa M (fun _ => 1) b q = 1 :=
    h.hq.symm.kappa_one_sq (Ne.symm h.hub)
  have hbq : kappa M f b q = kappa (liftPair M u p q b) f' b p := by
    rw [kappa_eq_mul M f b q, hfq, kappa_eq_mul (liftPair M u p q b) f' b p]
    linear_combination (kappa (liftPair M u p q b) (fun _ => 1) b p * f' p) * hsq
  rw [kappa_congr_val (M := M) (v := v) hfp]
  by_cases hvu : v = u
  · subst hvu
    rw [h.hq.kappa_swap h.hub f, hbq, h.kappa_lift_b,
      h.ends_lift.kappa_other f' h.hua h.hub]
    ring
  by_cases hvb : v = b
  · subst hvb
    rw [h.hp.kappa_other f' hvu (Ne.symm h.hab), hbq, zero_add]
  by_cases hva : v = a
  · subst hva
    rw [h.hq.kappa_other f hvu hvb, add_zero, h.kappa_lift_a]
  · rw [h.hp.kappa_other f' hvu hva, h.hq.kappa_other f hvu hvb,
      h.ends_lift.kappa_other f' hva hvb]
    ring
end PairData
end ThreeFlow
