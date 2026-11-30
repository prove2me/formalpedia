-- Prove2me | solution 1 for SumsDifferences.CoupledForms.HL_nil
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:22:04.827293+00:00
-- url     : https://prove2.me/submissions/2a558da7-6102-4955-8b7d-7ff10e9263ae

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Theorems.hex_43.hex_7e.Thm_SumsDifferences_CoupledForms_pw_nonneg
public import Theorems.hex_55.hex_3f.Thm_SumsDifferences_CoupledForms_pw_sum
public import Theorems.hex_14.hex_62.Thm_SumsDifferences_pushEntropy_le_log_card
public import Theorems.hex_5c.hex_32.Thm_SumsDifferences_pushEntropy_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledForms
theorem _root_.solution (Γ : Finset (G × G)) (hΓ : Γ.Nonempty) : HL Γ [] = 0 := by
  classical
  refine le_antisymm ?_ (pushEntropy_nonneg (pw_nonneg Γ) (pw_sum hΓ))
  have := pushEntropy_le_log_card (s := Γ ×ˢ Γ) (p := pw Γ)
    (f := fun q => ([] : List V4).map fun c => form c q) (t := {[]}) (pw_nonneg Γ) (pw_sum hΓ)
    (fun q _ => by simp)
  simpa [HL] using this
end SumsDifferences.CoupledForms
