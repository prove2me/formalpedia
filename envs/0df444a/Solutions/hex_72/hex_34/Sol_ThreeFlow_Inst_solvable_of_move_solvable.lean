-- Prove2me | solution 1 for ThreeFlow.Inst.solvable_of_move_solvable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:21:34.421673+00:00
-- url     : https://prove2.me/submissions/00c733b2-902c-4730-8670-88426a78e2eb

module
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Theorems.hex_09.hex_8b.Thm_ThreeFlow_bd_moveEnd
public import Theorems.hex_93.hex_bd.Thm_ThreeFlow_Inst_EdgeUV_not_cut_z
public import Theorems.hex_44.hex_2f.Thm_ThreeFlow_Inst_cut_z_moveEnd
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_42.hex_f5.Thm_ThreeFlow_kappa_congr_val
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
open ThreeFlow.Inst
variable {I : Inst V E} {e : E} {u v : V} {s : ZMod 3}
namespace ThreeFlow.Inst
theorem _root_.solution (h : EdgeUV I e u v) (hsol : (I.move e u s).Solvable) :
    I.Solvable := by
  obtain ⟨f, hf0, hfD, hfb⟩ := hsol
  have hcz := cut_z_moveEnd h
  have hfe : f e = s := by
    have := hfD e (by
      change e ∈ (moveEnd I.M e u I.z).cut {I.z}
      rw [hcz]
      exact mem_insert_self _ _)
    simpa [move] using this
  refine ⟨f, hf0, fun e' he' => ?_, ?_⟩
  · have hne : e' ≠ e := fun h' => h.not_cut_z (h' ▸ he')
    have := hfD e' (by
      change e' ∈ (moveEnd I.M e u I.z).cut {I.z}
      rw [hcz]
      exact mem_insert_of_mem he')
    simpa [move, Function.update_of_ne hne] using this
  · funext x
    have h1 := bd_moveEnd I.M e u I.z f x
    have h2 := congrFun hfb x
    change (moveEnd I.M e u I.z).bd f x = I.β x - kappa I.M (fun _ => s) x e +
      kappa (moveEnd I.M e u I.z) (fun _ => s) x e at h2
    rw [h2, kappa_congr_val (g := f) (h := fun _ => s) hfe,
      kappa_congr_val (M := moveEnd I.M e u I.z) (g := f) (h := fun _ => s) hfe] at h1
    linear_combination -h1
end ThreeFlow.Inst
