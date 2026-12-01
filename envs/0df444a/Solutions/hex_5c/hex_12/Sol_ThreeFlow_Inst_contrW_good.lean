-- Prove2me | solution 1 for ThreeFlow.Inst.contrW_good
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:15:05.20014+00:00
-- url     : https://prove2.me/submissions/27e53bde-c590-4b3e-b4b2-14a5674a1a65

module
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
public import Theorems.hex_9e.hex_9b.Thm_ThreeFlow_mem_contrM_act
public import Theorems.hex_a6.hex_6d.Thm_ThreeFlow_contrM_bd_of_not_mem
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_71.hex_b0.Thm_P2M_ThreeFlow_Inst_contrW___eq_efb2b391be78
public import Theorems.hex_da.hex_a3.Thm_ThreeFlow_Inst_expand_subset_W
public import Theorems.hex_dc.hex_25.Thm_ThreeFlow_Inst_expand_nonempty
public import Theorems.hex_88.hex_ad.Thm_ThreeFlow_Inst_expand_ne_W
public import Theorems.hex_3d.hex_af.Thm_ThreeFlow_Inst_contrW_bs
public import Theorems.hex_de.hex_94.Thm_ThreeFlow_Inst_contrW_cut
public import Theorems.hex_05.hex_ff.Thm_ThreeFlow_Inst_z_not_mem_of
public import Theorems.hex_55.hex_e9.Thm_ThreeFlow_Inst_contrW_cut_z
public import Theorems.hex_a8.hex_e9.Thm_ThreeFlow_Inst_mem_W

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
theorem _root_.solution (hI : I.Good) (ha : a ∈ A) (hAW : A ⊆ I.W) : (I.contrW A a).Good := by
  have hz := z_not_mem_of hAW
  have haz : a ≠ I.z := (mem_W.mp (hAW ha)).1
  have hAS : A ⊆ I.S := fun v hv => (mem_W.mp (hAW hv)).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hI.z_mem, hz⟩)
  · intro e he
    have he' := (mem_contrM_act I.M).mp he
    obtain ⟨h1, h2⟩ := hI.ends e he'.1
    simp only [contrW, contrM, mem_insert, mem_sdiff]
    constructor
    · split_ifs with h
      · exact Or.inl rfl
      · exact Or.inr ⟨h1, h⟩
    · split_ifs with h
      · exact Or.inl rfl
      · exact Or.inr ⟨h2, h⟩
  · intro v hv
    simp only [contrW, mem_insert, mem_sdiff, not_or, not_and, not_not] at hv ⊢
    rw [if_neg hv.1]
    split_ifs with h
    · rfl
    · exact hI.β_out v fun hS => h (hv.2 hS)
  · simp only [contrW_β_eq ha, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
    have hsplit : ∀ v, I.β v = (if v ∈ A then I.β v else 0) + (if v ∈ A then 0 else I.β v) := by
      intro v
      split_ifs <;> simp
    refine Eq.trans ?_ hI.sum_β
    conv_rhs => rw [sum_congr rfl fun v _ => hsplit v]
    rw [sum_add_distrib, sum_ite_mem, univ_inter]
    rfl
  · intro e he
    change e ∈ (I.contrW A a).M.cut {I.z} at he
    rw [contrW_cut_z ha hAW] at he
    exact hI.D_ne e he
  · change (contrM I.M A a).bd I.D I.z =
      (if I.z = a then I.bs A else if I.z ∈ A then 0 else I.β I.z)
    rw [contrM_bd_of_not_mem I.M ha _ hz, if_neg (Ne.symm haz), if_neg hz]
    exact hI.D_bd
  · change RootOK ((I.contrW A a).M.cut {I.z}).card
      (if I.z = a then I.bs A else if I.z ∈ A then 0 else I.β I.z)
    rw [contrW_cut_z ha hAW, if_neg (Ne.symm haz), if_neg hz]
    exact hI.root
  · intro B hB hne hW
    rw [contrW_cut ha hAW hB, contrW_bs ha hAW hB]
    exact hI.cuts _ (expand_subset_W ha hAW hB) (expand_nonempty hne) (expand_ne_W ha hAW hB hW)
end ThreeFlow.Inst
