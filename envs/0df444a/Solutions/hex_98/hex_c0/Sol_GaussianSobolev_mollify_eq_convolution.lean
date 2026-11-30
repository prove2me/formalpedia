-- Prove2me | solution 1 for GaussianSobolev.mollify_eq_convolution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:14:48.774339+00:00
-- url     : https://prove2.me/submissions/9dcfb8d8-986c-4336-8ba1-f8732b5aa437

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology Convolution Pointwise
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {n : ℕ} {ε : ℝ} (f : E n → ℝ) :
    mollify ε f = f ⋆[mulLR, volume] (stdMollifierPi n ε) := by
  ext x
  unfold mollify
  rw [convolution]
  conv_lhs =>
    arg 2; ext y
    rw [show f (x - y) * stdMollifierPi n ε y = mulLR (f (x - y)) (stdMollifierPi n ε y) by rfl]
  have h_eq : ∫ y : E n, mulLR (f (x - y)) (stdMollifierPi n ε y) =
      ∫ y : E n, mulLR (f y) (stdMollifierPi n ε (x - y)) := by
    have h := MeasureTheory.integral_sub_left_eq_self
      (fun y => mulLR (f y) (stdMollifierPi n ε (x - y))) volume x
    convert h using 1
    congr 1
    funext y
    simp only [sub_sub_cancel]
  rw [h_eq]
end GaussianSobolev
