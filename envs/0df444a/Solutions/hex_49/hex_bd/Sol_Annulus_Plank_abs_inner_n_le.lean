-- Prove2me | solution 1 for Annulus.Plank.abs_inner_n_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:04:21.036297+00:00
-- url     : https://prove2.me/submissions/9d11c977-3248-4f2c-8b73-6d14f44e4a99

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
open Annulus.Plank
namespace Annulus.Plank
theorem _root_.solution (P Q : Plank) : |inner ℝ P.n Q.n| ≤ 1 := by
  have := abs_real_inner_le_norm P.n Q.n
  rwa [P.norm_n, Q.norm_n, mul_one] at this
end Annulus.Plank
