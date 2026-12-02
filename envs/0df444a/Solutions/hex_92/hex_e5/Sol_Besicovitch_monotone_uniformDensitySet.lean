-- Prove2me | solution 1 for Besicovitch.monotone_uniformDensitySet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:11:19.95421+00:00
-- url     : https://prove2.me/submissions/329789f4-1291-4b4e-b53e-02d10ce4022f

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
theorem _root_.solution (mu : Measure X)
    (A : Set X) (gamma : ℝ) :
    Monotone fun m ↦ uniformDensitySet mu A gamma m := by
  intro m n hmn x hx
  refine ⟨hx.1, fun q hq hq_small ↦ hx.2 q hq ?_⟩
  refine hq_small.trans_le <| one_div_le_one_div_of_le (by positivity) ?_
  exact_mod_cast Nat.add_le_add_right hmn 1
end Besicovitch
