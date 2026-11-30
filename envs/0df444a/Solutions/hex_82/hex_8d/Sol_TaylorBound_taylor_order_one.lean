-- Prove2me | solution 1 for TaylorBound.taylor_order_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:22:59.86204+00:00
-- url     : https://prove2.me/submissions/022fd1fc-203a-4db6-bb0e-33d7161f771a

import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Theorems.hex_79.hex_23.Thm_TaylorBound_iteratedDeriv_two
import Theorems.hex_b8.hex_92.Thm_TaylorBound_differentiable_of_contDiff2

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function
open scoped ENNReal Topology
open TaylorBound
open EfronSteinApp RademacherApprox
variable (n : ℕ) [NeZero n]
namespace TaylorBound
theorem _root_.solution {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {a b : ℝ} (hab : a < b) :
    ∃ ξ ∈ Ioo a b,
    f b = f a + deriv f a * (b - a) + (1/2) * deriv (deriv f) ξ * (b - a)^2 := by
  -- Use taylor_mean_remainder_lagrange_iteratedDeriv with n = 1
  have hf' : ContDiffOn ℝ (1 + 1) f (uIcc a b) := by
    rw [uIcc_of_lt hab]
    norm_num
    exact hf.contDiffOn
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hab.ne hf'
  use ξ
  constructor
  · simpa [uIoo_of_lt hab] using hξ_mem
  -- taylorWithinEval f 1 (uIcc a b) a b = f(a) + f'(a)(b-a)
  have htaylor : taylorWithinEval f 1 (uIcc a b) a b = f a + deriv f a * (b - a) := by
    rw [uIcc_of_lt hab]
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    simp only [Nat.factorial_zero, Nat.cast_one]
    rw [iteratedDerivWithin_one]
    have hdiff : DifferentiableAt ℝ f a := (differentiable_of_contDiff2 hf).differentiableAt
    have huniq : UniqueDiffWithinAt ℝ (Icc a b) a :=
      uniqueDiffOn_Icc hab a (left_mem_Icc.mpr (le_of_lt hab))
    rw [hdiff.derivWithin huniq]
    simp only [smul_eq_mul]
    ring
  rw [htaylor] at hξ_eq
  -- The remainder term: iteratedDeriv 2 f = deriv (deriv f)
  have hremainder : iteratedDeriv 2 f ξ = deriv (deriv f) ξ := congrFun (iteratedDeriv_two f) ξ
  rw [hremainder] at hξ_eq
  -- Now simplify
  have hfact : (2 : ℕ).factorial = 2 := rfl
  simp only [hfact, Nat.cast_ofNat] at hξ_eq
  linarith [hξ_eq]
end TaylorBound
