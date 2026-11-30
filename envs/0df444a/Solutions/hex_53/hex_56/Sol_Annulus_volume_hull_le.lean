-- Prove2me | solution 1 for Annulus.volume_hull_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:21:05.851346+00:00
-- url     : https://prove2.me/submissions/9259d488-7269-48c2-a786-021ad7b6c3ec

module
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Theorems.hex_10.hex_5f.Thm_Annulus_hull_subset_strip
public import Theorems.hex_22.hex_ce.Thm_Annulus_kRho_pos
public import Theorems.hex_88.hex_83.Thm_Annulus_volume_strip_inter_ball_le


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution {P Q : Plank} {c : Plane} (hcP : c ∈ chord P) (hcQ : c ∈ chord Q) :
    volume (hull P Q) ≤ ENNReal.ofReal (8 * kRho ^ 2 * |inner ℝ (J P.n) Q.n|) := by
  refine (measure_mono (hull_subset_strip hcP hcQ)).trans ?_
  rw [inter_comm]
  refine (volume_strip_inter_ball_le P.norm_n P.mid _ 0 kRho).trans ?_
  apply ENNReal.ofReal_le_ofReal
  nlinarith [kRho_pos]
end Annulus
