-- Prove2me | solution 1 for GaussianSobolevReal.stdGaussianE_1_eq_map_gaussianReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:51:03.721496+00:00
-- url     : https://prove2.me/submissions/c5a8742c-d9ce-4b19-a418-21561c1d08e3

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Theorems.hex_94.hex_e2.Thm_GaussianSobolevReal_measurable_funUnique_symm
import Theorems.hex_27.hex_52.Thm_GaussianSobolevReal_measurePi_fin1_eq_gaussianReal

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
namespace GaussianSobolevReal
theorem _root_.solution :
    stdGaussianE 1 =
      Measure.map equivE1Real.symm (gaussianReal 0 1) := by
  show stdGaussianE 1 = Measure.map equivE1Real.symm (gaussianReal 0 1)
  unfold stdGaussianE stdGaussianPi
  rw [measurePi_fin1_eq_gaussianReal]
  rw [Measure.map_map (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.measurable
      measurable_funUnique_symm]
  congr 1
end GaussianSobolevReal
