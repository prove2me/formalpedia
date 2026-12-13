-- Prove2me | solution 3 for QEC.Coding.ProbabilisticConstruction.SphericalCap.area_cap_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:23:38.431723+00:00
-- url     : https://prove2.me/submissions/eceda0fc-a3bb-4268-acdd-d1d9f4d6a359

import Definitions.hex_6e.hex_46.Def_QEC_Coding_ProbabilisticConstruction_SphericalCap_ConeSlices
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import Definitions.hex_5d.hex_7f.Def_QEC_Coding_ProbabilisticConstruction_SphericalCap_Measure
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.ProbabilisticConstruction QEC.Coding.ProbabilisticConstruction.SphericalCap
open MeasureTheory Metric Set
open scoped ENNReal Pointwise
theorem solution (u : Sphere) (c : ℝ) : area (cap u c) ≠ ∞ := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold area; try unfold cap; first | rfl | simp_all | ring | omega | grind | aesop)
