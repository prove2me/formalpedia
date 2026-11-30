-- Prove2me | solution 1 for LeastSquares.EmpiricalSpace.continuous_coord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:15:51.728726+00:00
-- url     : https://prove2.me/submissions/4d400410-8b08-4261-9cc8-aea0c528b66a

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Theorems.hex_94.hex_25.Thm_LeastSquares_EmpiricalSpace_coord_sq_le
import Theorems.hex_d6.hex_46.Thm_LeastSquares_EmpiricalSpace_dist_nonneg
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
namespace EmpiricalSpace
theorem _root_.solution (n : ℕ) (i : Fin n) :
    Continuous (fun v : EmpiricalSpace n => v i) := by
  rw [Metric.continuous_iff]
  intro v ε hε
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  use ε / (Real.sqrt n + 1)
  refine ⟨by positivity, fun v' hdist => ?_⟩
  -- Need: |v' i - v i| < ε
  -- Key bound: |v' i - v i| ≤ √n · dist v' v
  have h_coord_bound : |v' i - v i| ≤ Real.sqrt n * dist v' v := by
    have h_sq : (v' i - v i)^2 ≤ n * (dist v' v)^2 := by
      have h := EmpiricalSpace.coord_sq_le n i (v' - v)
      change (v' i - v i)^2 ≤ n * (empiricalNorm n (v' - v))^2
      have hcoord : (v' - v : EmpiricalSpace n) i = v' i - v i := rfl
      simpa [hcoord] using h
    have h1 : Real.sqrt ((v' i - v i)^2) ≤ Real.sqrt (n * (dist v' v)^2) :=
      Real.sqrt_le_sqrt h_sq
    have h2 : Real.sqrt (n * (dist v' v)^2) = Real.sqrt n * Real.sqrt ((dist v' v)^2) :=
      Real.sqrt_mul (Nat.cast_nonneg n) _
    have h3 : Real.sqrt ((dist v' v)^2) = |dist v' v| := Real.sqrt_sq_eq_abs _
    have h4 : |dist v' v| = dist v' v := abs_of_nonneg (EmpiricalSpace.dist_nonneg n v' v)
    rw [Real.sqrt_sq_eq_abs] at h1
    rw [h2, h3, h4] at h1
    exact h1
  have h_sqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  calc |v' i - v i|
      ≤ Real.sqrt n * dist v' v := h_coord_bound
    _ < Real.sqrt n * (ε / (Real.sqrt n + 1)) := by
        apply mul_lt_mul_of_pos_left hdist h_sqrt_pos
    _ ≤ ε := by
        have h1 : Real.sqrt n ≤ Real.sqrt n + 1 := le_add_of_nonneg_right (by norm_num)
        have h2 : Real.sqrt n + 1 > 0 := by linarith
        calc Real.sqrt n * (ε / (Real.sqrt n + 1))
            = ε * (Real.sqrt n / (Real.sqrt n + 1)) := by ring
          _ ≤ ε * 1 := by nlinarith [div_le_one_of_le₀ h1 (le_of_lt h2)]
          _ = ε := mul_one ε
end EmpiricalSpace
end LeastSquares
