-- Prove2me | solution 1 for SumsDifferences.CoupledForms.HL_eq_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:35:56.932835+00:00
-- url     : https://prove2.me/submissions/89e0b3dc-9475-4406-8ee3-c2ab469a8633

module
public import Mathlib
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Definitions.hex_5f.hex_5f.Def_SumDifference_LinearFormsNormalForm
public import Theorems.hex_3e.hex_6d.Thm_SumsDifferences_CoupledForms_HL_eq_of_detEq
public import Theorems.hex_ac.hex_49.Thm_SumsDifferences_CoupledForms_HL_swap


set_option autoImplicit true
@[expose] public section
public section
open SumsDifferences
open SumsDifferences.CoupledForms
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledForms
theorem _root_.solution {Γ : Finset (G × G)}
    (hinj : ∀ q ∈ Γ, ∀ q' ∈ Γ, q.1 - q.2 = q'.1 - q'.2 → q = q')
    {l₁ l₂ : List V4} (h : hlEq l₁ l₂ = true) : HL Γ l₁ = HL Γ l₂ := by
  simp only [hlEq, Bool.or_eq_true] at h
  rcases h with h | h
  · exact HL_eq_of_detEq hinj h
  · rw [← HL_swap Γ l₂]; exact HL_eq_of_detEq hinj h
end SumsDifferences.CoupledForms
