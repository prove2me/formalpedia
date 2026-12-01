-- Prove2me | solution 1 for ThreeFlow.Inst.delete_good
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:11:33.077834+00:00
-- url     : https://prove2.me/submissions/f1536780-315d-4605-b702-3c09b26ea7ce

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Theorems.hex_8d.hex_f4.Thm_ThreeFlow_sum_univ_kappa
public import Theorems.hex_01.hex_88.Thm_ThreeFlow_kappa_of_not_crosses
public import Theorems.hex_53.hex_82.Thm_ThreeFlow_kappa_ne_zero_of_crosses
public import Theorems.hex_9f.hex_09.Thm_ThreeFlow_chi_eq_one
public import Theorems.hex_7b.hex_e1.Thm_ThreeFlow_chi_eq_zero
public import Theorems.hex_7f.hex_47.Thm_ThreeFlow_kappa_eq_zero_of_not_mem
public import Theorems.hex_cf.hex_4f.Thm_ThreeFlow_bd_delE
public import Theorems.hex_17.hex_79.Thm_ThreeFlow_cut_delE_subset
public import Theorems.hex_55.hex_3b.Thm_ThreeFlow_Inst_delete_d
public import Theorems.hex_55.hex_bf.Thm_ThreeFlow_Inst_delete_bs
public import Theorems.hex_f2.hex_8d.Thm_ThreeFlow_Inst_kappa_root_eq
public import Theorems.hex_d7.hex_1c.Thm_ThreeFlow_rootOK_sub_one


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
theorem _root_.solution {I : Inst V E} (hI : I.Good) {e : E} {s : ZMod 3} (hs : s ≠ 0)
    (hsD : e ∈ I.M.cut {I.z} → s = I.D e)
    (hc : ∀ A ⊆ I.W, A.Nonempty → A ≠ I.W →
      CutOK (I.d A - chi I.M A e) (I.bs A - ∑ v ∈ A, kappa I.M (fun _ => s) v e)) :
    (I.delete e s).Good := by
  refine ⟨hI.z_mem, fun e' he' => hI.ends e' (mem_of_mem_erase he'), fun v hv => ?_, ?_,
    fun e' he' => hI.D_ne e' (cut_delE_subset _ _ _ he'), ?_, ?_, ?_⟩
  · change I.β v - kappa I.M (fun _ => s) v e = 0
    rw [hI.β_out v hv, kappa_eq_zero_of_not_mem hI.ends hv, sub_zero]
  · simp only [delete, sum_sub_distrib, hI.sum_β, sum_univ_kappa, sub_zero]
  · have h := bd_delE I.M e I.D I.z
    simp only [delete]
    rw [← kappa_root_eq hsD, ← hI.D_bd, ← h]
    ring
  · change RootOK ((I.delete e s).d {I.z}) (I.β I.z - kappa I.M (fun _ => s) I.z e)
    rw [delete_d]
    by_cases hcr : Crosses I.M {I.z} e
    · rw [chi_eq_one hcr]
      have hk := kappa_ne_zero_of_crosses hcr (g := fun _ => s) hs
      rw [sum_singleton] at hk
      have := rootOK_sub_one hI.root (neg_ne_zero.mpr hk)
      simpa [sub_eq_add_neg] using this
    · rw [chi_eq_zero hcr, kappa_of_not_crosses hcr]
      simpa using hI.root
  · intro A hA hne hW
    rw [delete_d, delete_bs]
    exact hc A hA hne hW
end ThreeFlow.Inst
