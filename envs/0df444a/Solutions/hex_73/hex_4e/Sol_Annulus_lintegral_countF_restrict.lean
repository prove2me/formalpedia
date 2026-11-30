-- Prove2me | solution 1 for Annulus.lintegral_countF_restrict
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:36.35889+00:00
-- url     : https://prove2.me/submissions/3a36d746-0ddd-46d4-99de-bc116e7cd7af

module
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Definitions.hex_c7.hex_d0.Def_PlanksLean_Overlap_DenseDisk
public import Theorems.hex_c7.hex_44.Thm_Annulus_Plank_measurableSet_carrier
public import Theorems.hex_85.hex_8a.Thm_Annulus_countF_eq_sum


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
namespace Annulus
theorem _root_.solution (P : ι → Plank) (B : Set Plane) :
    ∫⁻ x in B, (countF P x : ℝ≥0∞) = ∑ i, volume ((P i).carrier ∩ B) := by
  simp_rw [countF_eq_sum]
  rw [lintegral_finset_sum _ fun i _ => measurable_one.indicator (P i).measurableSet_carrier]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_indicator_one (P i).measurableSet_carrier,
    Measure.restrict_apply (P i).measurableSet_carrier]
end Annulus
