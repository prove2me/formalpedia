-- Prove2me | solution 1 for Annulus.volume_eq_frame_preimage
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:18:20.292338+00:00
-- url     : https://prove2.me/submissions/07483b39-acab-4b6b-a238-934cec91fd01

module
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
public import Definitions.hex_62.hex_2e.Def_PlanksLean_Overlap_Basic
public import Theorems.hex_e9.hex_01.Thm_Annulus_volume_frame_preimage

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution (c e : Plane) (he : ‖e‖ = 1) (S : Set Plane) :
    volume S = volume (frame c e ⁻¹' S) := (volume_frame_preimage c e he S).symm
end Annulus
