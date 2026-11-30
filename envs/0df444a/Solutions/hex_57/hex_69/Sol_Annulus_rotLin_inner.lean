-- Prove2me | solution 1 for Annulus.rotLin_inner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:15:40.059247+00:00
-- url     : https://prove2.me/submissions/6e31ce20-eb76-42b2-ac46-236a8f6f6f31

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
namespace Annulus
theorem _root_.solution {e : Plane} (he : ‖e‖ = 1) (x y : Plane) :
    inner ℝ (rotLin e x) (rotLin e y) = inner ℝ x y := by
  have h1 : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have h2 : inner ℝ (J e) (J e) = 1 := by rw [inner_J_J, h1]
  simp only [rotLin, LinearMap.coe_mk, AddHom.coe_mk, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, inner_J_self, inner_self_J, h1, h2,
    RCLike.conj_to_real]
  rw [inner_eq_coord]; ring
end Annulus
