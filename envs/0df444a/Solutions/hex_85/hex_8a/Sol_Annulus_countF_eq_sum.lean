-- Prove2me | solution 1 for Annulus.countF_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:09:23.210656+00:00
-- url     : https://prove2.me/submissions/b8971160-9012-4cb5-ab87-8e70220b8b2e

module
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
public import Definitions.hex_62.hex_2e.Def_PlanksLean_Overlap_Basic

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
namespace Annulus
theorem _root_.solution (P : ι → Plank) (x : Plane) :
    (countF P x : ℝ≥0∞) = ∑ i, (P i).carrier.indicator 1 x := by
  classical
  simp only [countF, Finset.card_filter, Nat.cast_sum, Set.indicator_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> simp
end Annulus
