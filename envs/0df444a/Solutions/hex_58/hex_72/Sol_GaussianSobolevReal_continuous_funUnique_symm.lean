-- Prove2me | solution 1 for GaussianSobolevReal.continuous_funUnique_symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:47:18.590221+00:00
-- url     : https://prove2.me/submissions/f67ce4d3-8582-4c94-9a74-e1390899150d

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
theorem _root_.solution : Continuous (Equiv.funUnique (Fin 1) ℝ).symm := by
  simp only [Equiv.funUnique_symm_apply]
  exact continuous_pi (fun _ => continuous_id)
end GaussianSobolevReal
