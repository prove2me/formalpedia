-- Prove2me | solution 1 for Annulus.Plank.sin_ang_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:28:31.166406+00:00
-- url     : https://prove2.me/submissions/8e168d5d-6f61-4f78-a89b-49c14ab513a7

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Theorems.hex_07.hex_93.Thm_Annulus_Plank_sin_ang


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
open Annulus.Plank
namespace Annulus.Plank
theorem _root_.solution (P Q : Plank) : Real.sin (P.ang Q) = |inner ℝ (J P.n) Q.n| := P.sin_ang Q
end Annulus.Plank
