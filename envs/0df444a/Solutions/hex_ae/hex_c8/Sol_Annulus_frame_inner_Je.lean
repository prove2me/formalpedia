-- Prove2me | solution 1 for Annulus.frame_inner_Je
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:09:50.695099+00:00
-- url     : https://prove2.me/submissions/c0aeb73f-704b-41e6-ab74-4a76fe131a51

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution {c e : Plane} (he : ‖e‖ = 1) (p : ℝ × ℝ) :
    inner ℝ (frame c e p - c) (J e) = p.2 := by
  have h1 : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have h2 : inner ℝ (J e) (J e) = 1 := by rw [inner_J_J, h1]
  rw [show frame c e p - c = p.1 • e + p.2 • J e by simp only [frame]; abel]
  simp only [inner_add_left, inner_smul_left, h2, inner_self_J, RCLike.conj_to_real]
  ring
end Annulus
