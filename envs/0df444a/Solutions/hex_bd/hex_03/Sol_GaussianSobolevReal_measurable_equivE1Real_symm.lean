-- Prove2me | solution 1 for GaussianSobolevReal.measurable_equivE1Real_symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:48:29.974536+00:00
-- url     : https://prove2.me/submissions/d008ec1a-f01d-48e7-bf9e-88d087764312

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Theorems.hex_b4.hex_ae.Thm_GaussianSobolevReal_continuous_equivE1Real_symm

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
namespace GaussianSobolevReal
theorem _root_.solution : Measurable equivE1Real.symm :=
  continuous_equivE1Real_symm.measurable
end GaussianSobolevReal
