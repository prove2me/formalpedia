-- Prove2me | solution 2 for GaussianSobolevReal.measurable_funUnique_symm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:42:05.398175+00:00
-- url     : https://prove2.me/submissions/6896cd9a-0188-4360-90ec-008d9a036fe2

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
theorem solution : Measurable (Equiv.funUnique (Fin 1) ℝ).symm := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
