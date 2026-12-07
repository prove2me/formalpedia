-- Prove2me | solution 2 for GaussianSobolevReal.continuous_funUnique_symm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:39:46.624275+00:00
-- url     : https://prove2.me/submissions/65934736-bd8b-419e-9882-629d9f00fc81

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
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
