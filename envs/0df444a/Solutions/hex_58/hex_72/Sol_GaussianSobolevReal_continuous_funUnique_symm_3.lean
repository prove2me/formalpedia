-- Prove2me | solution 3 for GaussianSobolevReal.continuous_funUnique_symm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:10:22.276209+00:00
-- url     : https://prove2.me/submissions/bf3dad5a-6c59-4acd-88ec-e671c88a35c6

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
theorem solution : Continuous (Equiv.funUnique (Fin 1) ℝ).symm := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold Equiv.funUnique; try unfold symm; first | fun_prop | continuity | measurability | simp_all | aesop)
