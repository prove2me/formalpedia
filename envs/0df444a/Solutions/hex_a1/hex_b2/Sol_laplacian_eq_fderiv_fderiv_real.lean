-- Prove2me | solution 1 for laplacian_eq_fderiv_fderiv_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:38:28.319923+00:00
-- url     : https://prove2.me/submissions/76bf41c3-be5a-4c12-ae49-2858e2f44be9

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
variable {h : ℂ → ℝ}
theorem _root_.solution (g : ℂ → ℝ) (w : ℂ) :
    Laplacian.laplacian g w = fderiv ℝ (fderiv ℝ g) w 1 1 +
      fderiv ℝ (fderiv ℝ g) w Complex.I Complex.I := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
