-- Prove2me | solution 1 for SeveralComplexVariables.partialDeriv_reindex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:17:47.508223+00:00
-- url     : https://prove2.me/submissions/564ed8e8-7e65-4bf6-88f3-e5180cbd3b9b

module
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_d1.hex_ea.Def_SeveralComplexVariables_CauchyIntegral
public import Definitions.hex_97.hex_8a.Def_SeveralComplexVariables_Reindex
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
theorem _root_.solution (e : κ ≃ ι) (f : (κ → ℂ) → F) (z : ι → ℂ) (i : ι) :
    partialDeriv i (fun w => f (w ∘ e)) z = partialDeriv (e.symm i) f (z ∘ e) := by
  change deriv (fun w => f (update z i w ∘ e)) (z i) =
    deriv (fun w => f (update (z ∘ e) (e.symm i) w)) ((z ∘ e) (e.symm i))
  simp only [update_comp_equiv, comp_apply, e.apply_symm_apply]
end SeveralComplexVariables
