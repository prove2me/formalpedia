-- Prove2me | solution 1 for Besicovitch.exists_mem_uniformDensitySet_of_lt_lowerOneDensity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:18:02.553434+00:00
-- url     : https://prove2.me/submissions/48c6ce77-59aa-4de8-9ab1-560c606788f7

module
public import Definitions.hex_14.hex_41.Def_Besicovitch_Measure_DensityBasic
public import Mathlib.MeasureTheory.Measure.Prod
public import Definitions.hex_70.hex_8f.Def_Besicovitch_Measure_UniformDensity
public import Theorems.hex_fc.hex_3d.Thm_Besicovitch_lowerOneDensity_eventually_ball_measure_gt
public import Theorems.hex_a9.hex_db.Thm_Besicovitch_restrict_hausdorffMeasure_ball


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
namespace Besicovitch
theorem _root_.solution [BorelSpace X]
    {A : Set X} {x : X} {γ : ℝ}
    (hx : x ∈ A) (hγ : 0 ≤ γ) (hdensity : ENNReal.ofReal γ < lowerOneDensity A x) :
    ∃ m : ℕ, x ∈ uniformDensitySet (μH[1].restrict A) A γ m := by
  obtain ⟨scale, hscale, hmass⟩ :=
    lowerOneDensity_eventually_ball_measure_gt hγ hdensity
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hscale
  refine ⟨m, hx, fun q hq hq_small ↦ ?_⟩
  rw [restrict_hausdorffMeasure_ball]
  exact (hmass q hq (hq_small.trans hm)).le
end Besicovitch
