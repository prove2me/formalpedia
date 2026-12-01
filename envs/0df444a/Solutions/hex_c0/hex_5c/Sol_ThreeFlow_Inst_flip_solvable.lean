-- Prove2me | solution 1 for ThreeFlow.Inst.flip_solvable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:34:46.066057+00:00
-- url     : https://prove2.me/submissions/fb5e644d-b763-48c4-9293-fc7d1d797a65

module
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip
public import Theorems.hex_ad.hex_83.Thm_ThreeFlow_Inst_flip_M
public import Theorems.hex_0b.hex_46.Thm_ThreeFlow_Inst_flip_S
public import Theorems.hex_c1.hex_7d.Thm_ThreeFlow_Inst_flip_z
public import Theorems.hex_88.hex_37.Thm_P2M_ThreeFlow_Inst_flip___b6a47d8792f4
public import Theorems.hex_49.hex_5a.Thm_ThreeFlow_Inst_flip_D
public import Theorems.hex_df.hex_74.Thm_ThreeFlow_Inst_zmod3_three
public import Theorems.hex_54.hex_d3.Thm_P2M_ThreeFlow_bd_update__889dee6f8f4a
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_ca.hex_78.Thm_ThreeFlow_kappa_eq_mul
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z
attribute [local simp] ThreeFlow.Inst.forty_z


attribute [local simp] ThreeFlow.Inst.flip_M
attribute [local simp] ThreeFlow.Inst.flip_S
attribute [local simp] ThreeFlow.Inst.flip_z

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E}
namespace ThreeFlow.Inst
theorem _root_.solution {e : E} (he : e ∈ I.M.cut {I.z}) (h : (I.flip e).Solvable) : I.Solvable := by
  obtain ⟨f, hf0, hfD, hfb⟩ := h
  have hfe : f e = -I.D e := by
    rw [hfD e he, flip_D, Function.update_self]
  refine ⟨Function.update f e (-f e), fun e' he' => ?_, fun e' he' => ?_, ?_⟩
  · by_cases h : e' = e
    · subst h
      simpa using hf0 e' he'
    · rw [Function.update_of_ne h]
      exact hf0 e' he'
  · by_cases h : e' = e
    · subst h
      rw [Function.update_self, hfe, neg_neg]
    · rw [Function.update_of_ne h, hfD e' he', flip_D, Function.update_of_ne h]
  · funext v
    have h1 := congrFun hfb v
    rw [flip_β] at h1
    change I.M.bd f v = _ at h1
    rw [bd_update', h1, hfe, kappa_eq_mul I.M I.D v e]
    linear_combination (kappa I.M (fun _ => 1) v e * I.D e) * zmod3_three 1
end ThreeFlow.Inst
