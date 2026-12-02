-- Prove2me | solution 1 for Besicovitch.Example.graphMap_eq_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:06:57.077315+00:00
-- url     : https://prove2.me/submissions/0e5cc905-3ff4-4971-a7fb-9dd0a2857816

module
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
public import Definitions.hex_f2.hex_f9.Def_Besicovitch_Example_Measurable
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.Jacobian
public import Definitions.hex_ec.hex_16.Def_Besicovitch_Example_Reduction
public import Theorems.hex_27.hex_b3.Thm_Besicovitch_Example_graphMap_eq_of_apply_one
public import Theorems.hex_76.hex_7d.Thm_Besicovitch_Example_mem_besicovitchSet_iff

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {p : Plane} (hp : p ∈ besicovitchSet) : graphMap (p 0) = p :=
  graphMap_eq_of_apply_one (mem_besicovitchSet_iff.mp hp).2
end Besicovitch.Example
