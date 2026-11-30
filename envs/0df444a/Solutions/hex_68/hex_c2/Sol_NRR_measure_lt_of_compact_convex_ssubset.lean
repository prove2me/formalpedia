-- Prove2me | solution 1 for NRR.measure_lt_of_compact_convex_ssubset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:36:49.613258+00:00
-- url     : https://prove2.me/submissions/e792c477-a197-4421-b832-534bda7980f2

import Mathlib
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Definitions.hex_50.hex_73.Def_NRR_Geometry_ConvexBody_PositiveAreaInterior
import Definitions.hex_59.hex_00.Def_NRR_BodySpace_AreaRigidity
import Theorems.hex_dc.hex_9b.Thm_NRR_Geometry_ConvexBody_closure_eq
import Theorems.hex_f0.hex_65.Thm_NRR_Geometry_ConvexBody_interior_subset
import Theorems.hex_aa.hex_b6.Thm_NRR_Geometry_ConvexBody_isClosed
import Theorems.hex_06.hex_96.Thm_NRR_Halfspace_isClosed
attribute [local simp] NRR.Geometry.ConvexBody.closure_eq



set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open MeasureTheory Metric
open NRR.Geometry
open NRR
namespace NRR
theorem _root_.solution
    {C D : Set Plane}
    (hCcomp : IsCompact C) (hDcomp : IsCompact D)
    (hCconv : Convex ℝ C) (hDconv : Convex ℝ D)
    (hCD : C ⊂ D)
    (hDint : (interior D).Nonempty) :
    (volume C).toReal < (volume D).toReal := by
  have h_area_lt : (volume C) < (volume D) := by
    obtain ⟨x, hx⟩ : ∃ x : Plane, x ∈ interior D ∧ x ∉ C := by
      by_contra! h;
      have := hDconv.closure_interior_eq_closure_of_nonempty_interior hDint;
      exact hCD.2 ( by rw [ hDcomp.isClosed.closure_eq ] at this; exact this ▸ closure_minimal ( Set.subset_def.mpr h ) hCcomp.isClosed );
    obtain ⟨ε, hε⟩ : ∃ ε > 0, Metric.ball x ε ⊆ interior D := by
      exact Metric.isOpen_iff.mp ( isOpen_interior ) x hx.1
    obtain ⟨δ, hδ⟩ : ∃ δ > 0, Metric.ball x δ ⊆ Cᶜ := by
      exact Metric.mem_nhds_iff.mp ( hCcomp.isClosed.isOpen_compl.mem_nhds hx.2 )
    set r := min ε δ with hr_def
    have hr_pos : 0 < r := by
      exact lt_min hε.1 hδ.1
    have hr_ball : Metric.ball x r ⊆ D ∧ Disjoint (Metric.ball x r) C := by
      exact ⟨ Set.Subset.trans ( Metric.ball_subset_ball ( min_le_left _ _ ) ) ( Set.Subset.trans hε.2 ( interior_subset ) ), Set.disjoint_left.mpr fun y hy₁ hy₂ => hδ.2 ( Metric.ball_subset_ball ( min_le_right _ _ ) hy₁ ) hy₂ ⟩;
    have h_volume : volume C + volume (Metric.ball x r) ≤ volume D := by
      rw [ ← MeasureTheory.measure_union ];
      · exact MeasureTheory.measure_mono ( Set.union_subset hCD.1 hr_ball.1 );
      · exact hr_ball.2.symm;
      · exact measurableSet_ball;
    refine' lt_of_lt_of_le _ h_volume;
    refine' ENNReal.lt_add_right _ _;
    · exact hCcomp.measure_lt_top.ne;
    · exact ne_of_gt ( Metric.measure_ball_pos _ _ hr_pos );
  gcongr;
  exact hDcomp.measure_lt_top.ne
end NRR
