-- Prove2me | solution 1 for Annulus.norm_neg_smul_J
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:11:24.447213+00:00
-- url     : https://prove2.me/submissions/743cac69-ad98-4496-a991-5d0bbeab6a0a

module
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {n : Plane} (hn : ‖n‖ = 1) :
    ‖-σ • J n‖ = 1 := by
  rw [norm_smul, norm_J, hn, mul_one, Real.norm_eq_abs, abs_neg]
  rcases hσ with rfl | rfl <;> simp
end Annulus
