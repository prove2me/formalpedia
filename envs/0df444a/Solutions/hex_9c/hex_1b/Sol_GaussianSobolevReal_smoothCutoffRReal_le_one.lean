-- Prove2me | solution 1 for GaussianSobolevReal.smoothCutoffRReal_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:17:01.177288+00:00
-- url     : https://prove2.me/submissions/c05cddb5-1b49-4910-99cd-8fd0867bf630

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Theorems.hex_e1.hex_bd.Thm_GaussianSobolev_smoothCutoff_le_one


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
namespace GaussianSobolevReal
theorem _root_.solution (R : ℝ) (x : ℝ) : smoothCutoffRReal R x ≤ 1 :=
  GaussianSobolev.smoothCutoff_le_one _
end GaussianSobolevReal
