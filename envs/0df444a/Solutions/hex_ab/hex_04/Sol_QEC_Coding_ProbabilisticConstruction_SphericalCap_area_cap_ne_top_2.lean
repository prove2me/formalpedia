-- Prove2me | solution 2 for QEC.Coding.ProbabilisticConstruction.SphericalCap.area_cap_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:56:17.208497+00:00
-- url     : https://prove2.me/submissions/872728d6-f302-402d-ac9b-ffcbd929407a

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
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
