-- Prove2me | solution 1 for SumsDifferences.CoupledForms.HL_swap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:22:03.854685+00:00
-- url     : https://prove2.me/submissions/d98679a7-b24a-4173-ad3f-5300eeccebc3

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Theorems.hex_15.hex_5b.Thm_SumsDifferences_CoupledEntropy_pushEntropy_reindex


set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledForms
theorem _root_.solution (Γ : Finset (G × G)) (l : List V4) : HL Γ (l.map sw4) = HL Γ l := by
  classical
  have hinjs : Set.InjOn (Prod.swap : (G × G) × (G × G) → (G × G) × (G × G)) ↑(Γ ×ˢ Γ) :=
    fun a _ b _ h => Prod.swap_injective h
  have himg : (Γ ×ˢ Γ).image Prod.swap = Γ ×ˢ Γ := by
    ext q; simp
  have h := pushEntropy_reindex (p := pw Γ) (p' := pw Γ) Prod.swap hinjs
    (fun q _ => by simp [pw, productLaw]) (fun q => l.map fun c => form c q)
  rw [himg] at h
  unfold HL
  rw [← h]
  congr 1
  funext q
  simp only [List.map_map]
  refine List.map_congr_left fun c _ => ?_
  simp [sw4, form]
  abel
end SumsDifferences.CoupledForms
