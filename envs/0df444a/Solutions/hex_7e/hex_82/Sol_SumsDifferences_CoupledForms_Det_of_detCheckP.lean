-- Prove2me | solution 1 for SumsDifferences.CoupledForms.Det_of_detCheckP
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:14:18.740669+00:00
-- url     : https://prove2.me/submissions/a5ecfec8-97f4-4819-9c71-174d28889a98

module
public import Mathlib
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Definitions.hex_5f.hex_5f.Def_SumDifference_LinearFormsNormalForm
public import Theorems.hex_59.hex_b0.Thm_SumsDifferences_CoupledForms_Det_of_verifyWit

set_option autoImplicit true
@[expose] public section
public section
open SumsDifferences
open SumsDifferences.CoupledForms
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledForms
theorem _root_.solution {Γ : Finset (G × G)}
    (hinj : ∀ q ∈ Γ, ∀ q' ∈ Γ, q.1 - q.2 = q'.1 - q'.2 → q = q')
    {l : List V4} {P : Prep} {f : V4} (h : detCheckP l P f = true) : Det Γ l f := by
  unfold detCheckP at h
  split at h
  · exact Det_of_verifyWit hinj h
  · exact absurd h Bool.false_ne_true
end SumsDifferences.CoupledForms
