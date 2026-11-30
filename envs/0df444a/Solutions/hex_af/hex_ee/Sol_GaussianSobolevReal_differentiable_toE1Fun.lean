-- Prove2me | solution 1 for GaussianSobolevReal.differentiable_toE1Fun
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:48:34.181952+00:00
-- url     : https://prove2.me/submissions/57519903-41a6-4416-8662-e3476e235620

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
namespace GaussianSobolevReal
theorem _root_.solution (f : ℝ → ℝ) (hf : Differentiable ℝ f) :
    Differentiable ℝ (toE1Fun f) :=
  hf.comp linearIsometryEquivE1Real.differentiable
end GaussianSobolevReal
