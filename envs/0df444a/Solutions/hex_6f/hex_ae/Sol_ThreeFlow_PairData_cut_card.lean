-- Prove2me | solution 1 for ThreeFlow.PairData.cut_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:25:26.756028+00:00
-- url     : https://prove2.me/submissions/9df8801c-055b-4e68-bc01-ba8ca0e2c97b

module
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Theorems.hex_f6.hex_c3.Thm_ThreeFlow_agreeOff_liftPair
public import Theorems.hex_f4.hex_41.Thm_ThreeFlow_PairData_chi_sum
public import Theorems.hex_37.hex_ff.Thm_ThreeFlow_PairData_chi_lift
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_38.hex_cd.Thm_ThreeFlow_cut_card_modify
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z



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
theorem _root_.solution (h : PairData M u p q a b) {A : Finset V} (huA : u ∉ A) :
    ((liftPair M u p q b).cut A).card + (if a ∈ A ∧ b ∈ A then 2 else 0) = (M.cut A).card := by
  have hc := cut_card_modify (agreeOff_liftPair M u p q b) A
  rw [sum_pair h.hpq, sum_pair h.hpq, h.chi_sum huA, h.chi_lift] at hc
  split_ifs at hc ⊢ <;> simp_all
end PairData
end ThreeFlow
