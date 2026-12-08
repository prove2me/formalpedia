-- Prove2me | solution 3 for GaussianSobolevReal.measurableEquivE1Real_symm_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:11:58.547607+00:00
-- url     : https://prove2.me/submissions/f1ff0350-3d62-4a18-8c82-ab34351000bb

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
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold measurableEquivE1Real.symm; try unfold equivE1Real.symm; first | fun_prop | continuity | measurability | simp_all | aesop)
