-- Prove2me | solution 1 for Besicovitch.uniformDensitySet_mono_level
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:12:15.980754+00:00
-- url     : https://prove2.me/submissions/32be9a95-095b-4a03-a4ba-b0844e07adbb

module
public import Definitions.hex_70.hex_8f.Def_Besicovitch_Measure_UniformDensity
public import Definitions.hex_37.hex_f3.Def_Besicovitch_Measure_CompactExhaustion
public import Definitions.hex_d8.hex_68.Def_Besicovitch_Measure_UniformDensityCompact

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
namespace Besicovitch
theorem _root_.solution {mu : Measure X}
    {A : Set X} {beta gamma : ℝ}
    {m : ℕ} (hbeta_gamma : beta ≤ gamma) :
    uniformDensitySet mu A gamma m ⊆ uniformDensitySet mu A beta m := by
  intro x hx
  refine ⟨hx.1, fun q hq hq_small ↦ ?_⟩
  apply (ENNReal.ofReal_le_ofReal ?_).trans (hx.2 q hq hq_small)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hbeta_gamma (by norm_num)) hq.le
end Besicovitch
