-- Prove2me | solution 1 for SumsDifferences.CoupledForms.Det_of_verifyWit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:13:11.751706+00:00
-- url     : https://prove2.me/submissions/9d021ca7-7afa-4c4d-8519-27a74abd2cd2

module
public import Mathlib
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Definitions.hex_5f.hex_5f.Def_SumDifference_LinearFormsNormalForm
public import Theorems.hex_82.hex_70.Thm_SumsDifferences_CoupledForms_lcI_eq_lc
public import Theorems.hex_d9.hex_fc.Thm_SumsDifferences_CoupledForms_Det_gen


set_option autoImplicit true
@[expose] public section
public section
open SumsDifferences
open SumsDifferences.CoupledForms
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledForms
theorem _root_.solution {Γ : Finset (G × G)}
    (hinj : ∀ q ∈ Γ, ∀ q' ∈ Γ, q.1 - q.2 = q'.1 - q'.2 → q = q')
    {l : List V4} {f : V4} {w : List ℤ × List ℤ × List ℤ × V4} (h : verifyWit l f w = true) :
    Det Γ l f := by
  obtain ⟨m, m₁, m₂, a, b, c, e⟩ := w
  simp only [verifyWit, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hf, h₁⟩, h₂⟩ := h
  refine Det.gen hinj m m₁ m₂ a b c e ?_ ?_ ?_
  · rw [hf, ← lcI_eq_lc]; rfl
  · rwa [← lcI_eq_lc]
  · rwa [← lcI_eq_lc]
end SumsDifferences.CoupledForms
