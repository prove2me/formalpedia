-- Prove2me | solution 1 for ThreeFlow.Inst.solvable_of_delete
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:10:38.918508+00:00
-- url     : https://prove2.me/submissions/991e5a9c-d866-4ed4-8609-e958a0a6329c

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Theorems.hex_42.hex_f5.Thm_ThreeFlow_kappa_congr_val
public import Theorems.hex_cf.hex_4f.Thm_ThreeFlow_bd_delE
public import Theorems.hex_29.hex_42.Thm_SixFlow_MG_bd_congr
public import Theorems.hex_fb.hex_83.Thm_SixFlow_MG_mem_cut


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
theorem _root_.solution {I : Inst V E} {e : E} {s : ZMod 3} (hs : s ≠ 0)
    (hsD : e ∈ I.M.cut {I.z} → s = I.D e) (h : (I.delete e s).Solvable) : I.Solvable := by
  obtain ⟨f, hf0, hfD, hfb⟩ := h
  refine ⟨Function.update f e s, fun e' he' => ?_, fun e' he' => ?_, ?_⟩
  · by_cases h : e' = e
    · subst h
      simpa using hs
    · rw [Function.update_of_ne h]
      exact hf0 e' (mem_erase.mpr ⟨h, he'⟩)
  · by_cases h : e' = e
    · subst h
      simpa using hsD he'
    · rw [Function.update_of_ne h]
      refine hfD e' ?_
      rw [MG.mem_cut] at he' ⊢
      exact ⟨mem_erase.mpr ⟨h, he'.1⟩, he'.2⟩
  · funext v
    have h1 := bd_delE I.M e (Function.update f e s) v
    have h2 : (delE I.M e).bd (Function.update f e s) v = (delE I.M e).bd f v :=
      congrFun (MG.bd_congr (M := delE I.M e) (fun e' he' =>
        Function.update_of_ne (ne_of_mem_erase (show e' ∈ I.M.act.erase e from he')) _ _)) v
    have h3 := congrFun hfb v
    simp only [delete] at h3
    rw [← h1, h2, h3, kappa_congr_val (g := Function.update f e s) (h := fun _ => s) (by simp)]
    ring
end ThreeFlow.Inst
