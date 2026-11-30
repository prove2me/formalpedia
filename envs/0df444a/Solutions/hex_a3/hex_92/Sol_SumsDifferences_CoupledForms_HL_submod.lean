-- Prove2me | solution 1 for SumsDifferences.CoupledForms.HL_submod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:10:49.740048+00:00
-- url     : https://prove2.me/submissions/271a9b5f-bcc5-4bd6-82fe-a15fd08bee2f

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Theorems.hex_43.hex_7e.Thm_SumsDifferences_CoupledForms_pw_nonneg
public import Theorems.hex_55.hex_3f.Thm_SumsDifferences_CoupledForms_pw_sum
public import Theorems.hex_bc.hex_ce.Thm_SumsDifferences_CoupledForms_HL_pair
public import Theorems.hex_70.hex_37.Thm_SumsDifferences_CoupledForms_HL_triple
public import Theorems.hex_97.hex_6d.Thm_SumsDifferences_pushEntropy_submodular


set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledForms
theorem _root_.solution {Γ : Finset (G × G)} (hΓ : Γ.Nonempty) (l₁ l₂ l₃ : List V4) :
    HL Γ (l₁ ++ l₂ ++ l₃) + HL Γ l₂ ≤ HL Γ (l₁ ++ l₂) + HL Γ (l₂ ++ l₃) := by
  have h := pushEntropy_submodular (pw_nonneg Γ) (pw_sum hΓ) (fun q => l₁.map fun c => form c q)
    (fun q => l₂.map fun c => form c q) (fun q => l₃.map fun c => form c q)
  rw [HL_triple, HL_pair, HL_pair] at h
  exact h
end SumsDifferences.CoupledForms
