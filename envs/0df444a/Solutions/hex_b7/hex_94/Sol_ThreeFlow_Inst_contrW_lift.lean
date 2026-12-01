-- Prove2me | solution 1 for ThreeFlow.Inst.contrW_lift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:14:46.415007+00:00
-- url     : https://prove2.me/submissions/07cac852-87cf-4241-b310-ab536d6972c4

module
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
public import Theorems.hex_9e.hex_9b.Thm_ThreeFlow_mem_contrM_act
public import Theorems.hex_a6.hex_6d.Thm_ThreeFlow_contrM_bd_of_not_mem
public import Theorems.hex_72.hex_d8.Thm_ThreeFlow_contrM_bd_rep
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_55.hex_e9.Thm_ThreeFlow_Inst_contrW_cut_z
attribute [local simp] ThreeFlow.Inst.contrW_z

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E} {A : Finset V} {a : V}
namespace ThreeFlow.Inst
theorem _root_.solution (ha : a ∈ A) (hAW : A ⊆ I.W) {f : E → ZMod 3}
    (hf : (I.contrW A a).Solvable' f) :
    (∀ e ∈ I.M.act, ¬ Inside I.M A e → f e ≠ 0) ∧ (∀ e ∈ I.M.cut {I.z}, f e = I.D e) ∧
      (∀ v, v ∉ A → I.M.bd f v = I.β v) ∧ ∑ v ∈ A, I.M.bd f v = I.bs A := by
  obtain ⟨hf0, hfD, hfb⟩ := hf
  refine ⟨fun e he hin => hf0 e (mem_contrM_act I.M |>.mpr ⟨he, hin⟩), fun e he => ?_,
    fun v hv => ?_, ?_⟩
  · rw [← contrW_cut_z ha hAW] at he
    exact hfD e he
  · have := congrFun hfb v
    change (contrM I.M A a).bd f v = _ at this
    rw [contrM_bd_of_not_mem I.M ha f hv] at this
    rw [this]
    simp only [contrW]
    rw [if_neg (show v ≠ a from fun h => hv (h ▸ ha)), if_neg hv]
  · have := congrFun hfb a
    change (contrM I.M A a).bd f a = _ at this
    rw [contrM_bd_rep I.M ha f] at this
    rw [this]
    simp [contrW]
end ThreeFlow.Inst
