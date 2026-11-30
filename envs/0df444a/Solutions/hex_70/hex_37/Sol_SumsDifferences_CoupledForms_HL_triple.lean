-- Prove2me | solution 1 for SumsDifferences.CoupledForms.HL_triple
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:37.223383+00:00
-- url     : https://prove2.me/submissions/c6d18ad0-5064-47ba-890d-283721037574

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
theorem _root_.solution (Γ : Finset (G × G)) (l₁ l₂ l₃ : List V4) :
    pushEntropy (Γ ×ˢ Γ) (pw Γ) (fun q => (l₁.map fun c => form c q, l₂.map fun c => form c q,
      l₃.map fun c => form c q)) = HL Γ (l₁ ++ l₂ ++ l₃) := by
  refine pushEntropy_eq_of_comp (pw_nonneg Γ) (fun x => x.1 ++ x.2.1 ++ x.2.2)
    (fun y => (y.take l₁.length, (y.drop l₁.length).take l₂.length,
      y.drop (l₁.length + l₂.length))) ?_ ?_
  · intro q _; simp [List.map_append]
  · intro q _
    simp only [List.map_append, List.append_assoc]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · simp
    · simp [List.drop_append]
end SumsDifferences.CoupledForms
