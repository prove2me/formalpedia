-- Prove2me | solution 1 for Annulus.Plank.crossPt_mem_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:06.224941+00:00
-- url     : https://prove2.me/submissions/7dd93c15-979c-4f53-be9c-3d68de62871f

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Theorems.hex_e1.hex_99.Thm_Annulus_Plank_ang_ne_zero_iff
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
theorem _root_.solution {P Q : Plank} (h : P.ang Q ≠ 0) : P.crossPt Q ∈ Q.centerLine := by
  have hs := (P.ang_ne_zero_iff Q).1 h
  simp only [mem_centerLine, crossPt, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  field_simp
  ring
end Annulus.Plank
