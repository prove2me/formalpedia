-- Prove2me | solution 1 for GaussianSobolev.stdMollifierPi_pos_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:16:24.924851+00:00
-- url     : https://prove2.me/submissions/896a6758-8973-4a60-9455-268a6b6d5013

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Theorems.hex_aa.hex_50.Thm_GaussianSobolev_stdMollifierPi_integral_eq_one
import Theorems.hex_d6.hex_d5.Thm_GaussianSobolev_stdMollifierPi_nonneg


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology Convolution Pointwise
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    (∀ x, 0 ≤ stdMollifierPi n ε x) ∧ ∫ x, stdMollifierPi n ε x = 1 :=
  ⟨stdMollifierPi_nonneg ε hε, stdMollifierPi_integral_eq_one hε⟩
end GaussianSobolev
