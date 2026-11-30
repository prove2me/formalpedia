-- Prove2me | solution 1 for LeastSquares.empiricalProcess_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:10:12.400152+00:00
-- url     : https://prove2.me/submissions/c108a040-50f8-4087-a858-f5673f386b59

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
theorem _root_.solution (n : ℕ) (x : Fin n → X) (g₁ g₂ : X → ℝ) (w : Fin n → ℝ) :
    empiricalProcess n x g₁ w - empiricalProcess n x g₂ w =
    empiricalProcess n x (fun y => g₁ y - g₂ y) w := by
  simp only [empiricalProcess, ← Finset.sum_sub_distrib, ← mul_sub, mul_comm (w _), sub_mul]
end LeastSquares
