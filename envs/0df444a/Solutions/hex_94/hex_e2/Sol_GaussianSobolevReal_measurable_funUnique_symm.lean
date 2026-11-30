-- Prove2me | solution 1 for GaussianSobolevReal.measurable_funUnique_symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:49:46.904487+00:00
-- url     : https://prove2.me/submissions/eed3e4a7-45e8-4b3f-a137-280eef136e89

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Theorems.hex_58.hex_72.Thm_GaussianSobolevReal_continuous_funUnique_symm

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
namespace GaussianSobolevReal
theorem _root_.solution : Measurable (Equiv.funUnique (Fin 1) ℝ).symm :=
  continuous_funUnique_symm.measurable
end GaussianSobolevReal
