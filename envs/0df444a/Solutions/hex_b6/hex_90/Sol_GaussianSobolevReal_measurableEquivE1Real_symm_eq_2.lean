-- Prove2me | solution 2 for GaussianSobolevReal.measurableEquivE1Real_symm_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:24.696339+00:00
-- url     : https://prove2.me/submissions/cb097202-c261-4f0d-9b9f-426178d7904e

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
theorem solution : ⇑measurableEquivE1Real.symm = equivE1Real.symm := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
