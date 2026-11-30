-- Prove2me | solution 1 for SeveralComplexVariables.iteratedPartialDeriv_reindex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:42:20.941952+00:00
-- url     : https://prove2.me/submissions/5c96499b-f4c6-4115-b4af-0926519b6435

module
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_d1.hex_ea.Def_SeveralComplexVariables_CauchyIntegral
public import Definitions.hex_97.hex_8a.Def_SeveralComplexVariables_Reindex
public import Theorems.hex_74.hex_de.Thm_SeveralComplexVariables_partialDeriv_reindex
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii



set_option autoImplicit true
@[expose] public section
public section
open Complex Function MeasureTheory Set
open scoped Classical Real
open SeveralComplexVariables
variable {ι κ F : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
omit [Fintype ι] [Fintype κ]
namespace SeveralComplexVariables
theorem _root_.solution (e : κ ≃ ι) (f : (κ → ℂ) → F) (is : List ι)
    (z : ι → ℂ) :
    iteratedPartialDeriv is (fun w => f (w ∘ e)) z =
      iteratedPartialDeriv (is.map e.symm) f (z ∘ e) := by
  induction is generalizing z with
  | nil => rfl
  | cons i is ih =>
    simp only [iteratedPartialDeriv, List.map_cons]
    rw [show iteratedPartialDeriv is (fun w => f (w ∘ e)) =
      fun w => iteratedPartialDeriv (is.map e.symm) f (w ∘ e) by funext w; exact ih w]
    exact partialDeriv_reindex e _ z i
end SeveralComplexVariables
