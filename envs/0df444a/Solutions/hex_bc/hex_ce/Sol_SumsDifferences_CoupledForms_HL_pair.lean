-- Prove2me | solution 1 for SumsDifferences.CoupledForms.HL_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:05:01.709769+00:00
-- url     : https://prove2.me/submissions/a9ea8097-180f-42c1-ba5c-46f3075e35aa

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
theorem _root_.solution (Γ : Finset (G × G)) (l₁ l₂ : List V4) :
    pushEntropy (Γ ×ˢ Γ) (pw Γ) (fun q => (l₁.map fun c => form c q, l₂.map fun c => form c q))
      = HL Γ (l₁ ++ l₂) := by
  refine pushEntropy_eq_of_comp (pw_nonneg Γ) (fun x => x.1 ++ x.2)
    (fun y => (y.take l₁.length, y.drop l₁.length)) ?_ ?_
  · intro q _; simp [List.map_append]
  · intro q _
    simp only [List.map_append]
    refine Prod.ext ?_ ?_
    · simp
    · simp
end SumsDifferences.CoupledForms
