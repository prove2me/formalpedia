-- Prove2me | solution 2 for BookProof.RadialMollifier.radialBump_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:38.002521+00:00
-- url     : https://prove2.me/submissions/a4d6bd46-9c03-4f24-9369-f99145badba1

-- Generated from ChapterRadialMollifier.lean — theorem BookProof.RadialMollifier.radialBump_continuous
import Mathlib
import Definitions.hex_fc.hex_a4.Def_ChapterRadialMollifier
open BookProof.RadialMollifier



open MeasureTheory Metric Set Complex intervalIntegral Real
open scoped Convolution Topology ContDiff Real

noncomputable section
theorem solution : Continuous radialBump := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold radialBump; first | fun_prop | continuity | measurability | simp_all | aesop)
