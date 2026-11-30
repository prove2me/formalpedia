-- Prove2me | solution 1 for GaussianSobolev.stdMollifierKernel_integral_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:32:57.712017+00:00
-- url     : https://prove2.me/submissions/576532c5-695a-4209-b6c4-797884004323

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Theorems.hex_ae.hex_9b.Thm_GaussianSobolev_stdMollifierKernel_nonneg
import Theorems.hex_cf.hex_9b.Thm_GaussianSobolev_stdMollifierKernel_pos_of_abs_lt_one
import Theorems.hex_00.hex_e4.Thm_GaussianSobolev_stdMollifierKernel_integrableOn_Ioo

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution :
    0 < ∫ x in Set.Ioo (-1 : ℝ) 1, stdMollifierKernel x := by
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
  · -- The support intersects Ioo (-1) 1 with positive measure
    have h_supp : Set.Ioo (-1 : ℝ) 1 ⊆ Function.support stdMollifierKernel := by
      intro x hx
      simp only [Function.mem_support, ne_eq]
      have : 0 < stdMollifierKernel x := by
        simp only [Set.mem_Ioo] at hx
        exact stdMollifierKernel_pos_of_abs_lt_one (abs_lt.mpr hx)
      linarith
    calc volume (Function.support stdMollifierKernel ∩ Set.Ioo (-1) 1)
        = volume (Set.Ioo (-1 : ℝ) 1) := by
          congr 1
          ext x
          constructor
          · exact fun ⟨_, h2⟩ => h2
          · exact fun h => ⟨h_supp h, h⟩
      _ > 0 := by
          rw [Real.volume_Ioo]
          simp only [sub_neg_eq_add, one_add_one_eq_two, ENNReal.ofReal_pos]
          norm_num
  · -- Nonneg a.e.
    filter_upwards with x
    exact stdMollifierKernel_nonneg x
  · -- Integrable
    exact stdMollifierKernel_integrableOn_Ioo
end GaussianSobolev
