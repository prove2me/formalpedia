-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.map_weight_from_mapped_density
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T21:47:44.249101+00:00
-- url     : https://prove2.me/submissions/4493dccd-c584-4384-bb06-6fa399d92dcc

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution
    {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    (P : Measure Ω) (G : Ω → V) (hG : Measurable G)
    (g : V → ℝ≥0∞) (hg : Measurable g) :
    (P.withDensity (fun w => g (G w))).map G = (P.map G).withDensity g := by
  ext A hA
  rw [Measure.map_apply hG hA, withDensity_apply _ (hG hA), withDensity_apply _ hA, Measure.restrict_map hG hA]
  exact (lintegral_map hg hG).symm
