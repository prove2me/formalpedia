-- Prove2me | solution 1 for SumsDifferences.CoupledForms.HL_eq_of_det
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:52.174177+00:00
-- url     : https://prove2.me/submissions/01c536ca-529b-477b-b16c-fb676819b8ec

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Theorems.hex_43.hex_7e.Thm_SumsDifferences_CoupledForms_pw_nonneg
public import Theorems.hex_1c.hex_07.Thm_SumsDifferences_pushEntropy_eq_of_comp


set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledForms
theorem _root_.solution {Γ : Finset (G × G)} {l₁ l₂ : List V4}
    (h₁₂ : ∀ f ∈ l₂, Det Γ l₁ f) (h₂₁ : ∀ f ∈ l₁, Det Γ l₂ f) : HL Γ l₁ = HL Γ l₂ := by
  classical
  refine pushEntropy_eq_of_comp (pw_nonneg Γ)
    (fun y => l₂.map fun f => if h : Det Γ l₁ f then h.choose y else 0)
    (fun y => l₁.map fun f => if h : Det Γ l₂ f then h.choose y else 0) ?_ ?_
  · intro q hq
    refine List.map_congr_left fun f hf => ?_
    rw [dif_pos (h₁₂ f hf)]
    exact (h₁₂ f hf).choose_spec q hq
  · intro q hq
    refine List.map_congr_left fun f hf => ?_
    rw [dif_pos (h₂₁ f hf)]
    exact (h₂₁ f hf).choose_spec q hq
end SumsDifferences.CoupledForms
