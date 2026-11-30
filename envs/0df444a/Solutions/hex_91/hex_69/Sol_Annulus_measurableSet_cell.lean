-- Prove2me | solution 1 for Annulus.measurableSet_cell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:22:05.464738+00:00
-- url     : https://prove2.me/submissions/0591ac90-718b-4589-9c35-a6e90daec57b

module
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]
namespace Annulus
theorem _root_.solution (P : ι → Plank) (S A : Finset ι) : MeasurableSet (cell P S A) := by
  have : cell P S A = {y : Plane | ‖y‖ < 1} ∩ ⋂ k ∈ S,
      {y | (k ∈ A → inner ℝ y (P k).n < (P k).a) ∧ (k ∉ A → (P k).b < inner ℝ y (P k).n)} := by
    ext y; simp [cell]
  rw [this]
  refine (measurableSet_lt (by fun_prop) measurable_const).inter
    (Finset.measurableSet_biInter _ fun k _ => ?_)
  have hm : Measurable fun y : Plane => inner ℝ y (P k).n :=
    (continuous_id.inner continuous_const).measurable
  by_cases hk : k ∈ A
  · simp only [hk, true_implies, not_true_eq_false, false_implies, and_true]
    exact measurableSet_lt hm measurable_const
  · simp only [hk, false_implies, not_false_eq_true, true_implies, true_and]
    exact measurableSet_lt measurable_const hm
end Annulus
