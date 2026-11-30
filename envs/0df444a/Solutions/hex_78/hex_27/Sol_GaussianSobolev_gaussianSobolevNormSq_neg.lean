-- Prove2me | solution 1 for GaussianSobolev.gaussianSobolevNormSq_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:34:49.576983+00:00
-- url     : https://prove2.me/submissions/278ff9be-9cd4-480f-bd5a-01cffec46081

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution (f : E n → ℝ) (γ : Measure (E n)) :
    GaussianSobolevNormSq n (-f) γ = GaussianSobolevNormSq n f γ := by
  simp only [GaussianSobolevNormSq]
  congr 1
  · -- eLpNorm of -f equals eLpNorm of f
    have h := eLpNorm_neg f 2 γ
    exact congrArg (· ^ 2) h
  · -- For the gradient term: fderiv of -f is -fderiv f
    have h_eq : (fun x => ‖fderiv ℝ (-f) x‖) = (fun x => ‖fderiv ℝ f x‖) := by
      ext x
      rw [fderiv_neg]
      simp only [norm_neg]
    rw [h_eq]
end GaussianSobolev
