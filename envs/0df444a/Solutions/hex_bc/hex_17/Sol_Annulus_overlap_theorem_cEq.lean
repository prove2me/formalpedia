-- Prove2me | solution 1 for Annulus.overlap_theorem_cEq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:34:35.081199+00:00
-- url     : https://prove2.me/submissions/3d49b6e6-372e-4409-a1f5-16f4ef3ea2c1

module
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
public import Definitions.hex_b2.hex_27.Def_PlanksLean_Overlap_Approx
public import Theorems.hex_50.hex_77.Thm_Annulus_overlap_indexed
public import Theorems.hex_84.hex_a0.Thm_Annulus_excess_eq_excessF
public import Theorems.hex_b4.hex_7e.Thm_Annulus_hole_eq_holeF
public import Theorems.hex_22.hex_ce.Thm_Annulus_kRho_pos


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution : OverlapTheoremWith cEq := by
  refine ⟨kRho / 2000, by have := kRho_pos; positivity, fun F r hr hrOv hH => ?_⟩
  rw [hole_eq_holeF] at hH ⊢
  rw [excess_eq_excessF]
  exact overlap_indexed _ hr hrOv.le hH
end Annulus
