-- Prove2me | solution 1 for Annulus.Plank.crossPt_mem_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:07:22.012359+00:00
-- url     : https://prove2.me/submissions/5dc0182c-5909-4617-874c-8a95b147f069

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Theorems.hex_fe.hex_f8.Thm_Annulus_Plank_mem_centerLine

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
open Annulus.Plank
namespace Annulus.Plank
theorem _root_.solution (P Q : Plank) : P.crossPt Q ∈ P.centerLine := by
  have h1 : inner ℝ P.n P.n = 1 := by rw [real_inner_self_eq_norm_sq, P.norm_n]; norm_num
  simp only [mem_centerLine, crossPt, inner_add_left, inner_smul_left, h1, inner_J_self,
    RCLike.conj_to_real]
  ring
end Annulus.Plank
