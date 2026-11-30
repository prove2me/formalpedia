-- Prove2me | solution 1 for LeastSquares.empiricalProcess_isSubGaussian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:19:21.36427+00:00
-- url     : https://prove2.me/submissions/d72670e5-9257-44b2-abc9-d363a3fe9df9

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Theorems.hex_0a.hex_70.Thm_LeastSquares_empiricalProcess_increment_mgf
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
theorem _root_.solution (n : ℕ) (hn : 0 < n) (x : Fin n → X) :
    let μ := stdGaussianPi n
    let τ := subGaussianParam n
    ∀ g₁ g₂ : X → ℝ, ∀ t : ℝ,
      ∫ w, Real.exp (t * (empiricalProcess n x g₁ w - empiricalProcess n x g₂ w)) ∂μ ≤
      Real.exp (t^2 * τ^2 * (empiricalNorm n (diffValues n x g₁ g₂))^2 / 2) := by
  intro μ τ g₁ g₂ t
  -- Use the MGF formula we proved
  haveI : NeZero n := ⟨hn.ne'⟩
  rw [empiricalProcess_increment_mgf n x g₁ g₂ t]
  -- Show equality (which implies ≤) - both expressions are equal
  apply le_of_eq
  -- Rewrite τ^2 = 1/n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hτ : τ^2 = 1 / n := by
    show (subGaussianParam n)^2 = 1 / n
    simp only [subGaussianParam, div_pow, one_pow, sq_sqrt (le_of_lt hn_pos)]
  rw [hτ]
  congr 1; ring
end LeastSquares
