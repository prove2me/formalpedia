-- Prove2me | solution 1 for Besicovitch.Example.hausdorffMeasure_image_eq_zero_of_volume_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:08:35.810419+00:00
-- url     : https://prove2.me/submissions/a786b415-c20e-46a2-96f9-1c1227d65141

module
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
public import Definitions.hex_f2.hex_f9.Def_Besicovitch_Example_Measurable
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.Jacobian
public import Definitions.hex_ec.hex_16.Def_Besicovitch_Example_Reduction

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {K : ℝ≥0} {f : ℝ → Plane}
    (hf : LipschitzWith K f) {N : Set ℝ} (hN : volume N = 0) : μH[1] (f '' N) = 0 := by
  have h := hf.hausdorffMeasure_image_le zero_le_one N
  rw [hausdorffMeasure_real, hN, mul_zero] at h
  exact nonpos_iff_eq_zero.mp h
end Besicovitch.Example
