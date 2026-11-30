-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.exists_inner_outer_radius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:11:01.625163+00:00
-- url     : https://prove2.me/submissions/a475a77c-2738-4015-9383-784caf4e4778

import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
import Definitions.hex_a5.hex_31.Def_HumanVerification_CauchyCrofton_PolygonApproximation
import Theorems.hex_f0.hex_65.Thm_NRR_Geometry_ConvexBody_interior_subset
import Theorems.hex_60.hex_ab.Thm_NRR_Geometry_ConvexBody_isBounded
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact


set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (K : Body) (h0 : (0 : Point2) ∈ interior (K : Set Point2)) :
    ∃ ρ R : ℝ, 0 < ρ ∧ 0 < R ∧ Metric.ball (0 : Point2) ρ ⊆ (K : Set Point2) ∧
      (K : Set Point2) ⊆ Metric.closedBall (0 : Point2) R := by
  obtain ⟨ρ0, hρ0, hball⟩ := Metric.isOpen_iff.1 isOpen_interior 0 h0
  obtain ⟨R0, hR0⟩ := K.isCompact.isBounded.subset_closedBall (0 : Point2)
  refine ⟨ρ0, max R0 1, hρ0, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun x hx => interior_subset (hball hx), fun x hx => ?_⟩
  exact Metric.closedBall_subset_closedBall (le_max_left _ _) (hR0 hx)
end HumanVerification.CauchyCrofton
