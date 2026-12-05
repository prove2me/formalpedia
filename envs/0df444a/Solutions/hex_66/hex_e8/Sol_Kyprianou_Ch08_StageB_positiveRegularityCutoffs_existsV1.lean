-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.positiveRegularityCutoffs_existsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:31:40.767927+00:00
-- url     : https://prove2.me/submissions/aaa9e05c-dc2e-46ab-b031-c1edcca75a4e

import Definitions.hex_f7.hex_37.Def_Kyprianou_Ch08_CausalSmoothnessOperators_v1
import Mathlib.Tactic.Linarith
open MeasureTheory Set Filter Function Metric Kyprianou.Ch08.StageB
open scoped Topology ContDiff
set_option autoImplicit false

theorem solution (x₀ : ℝ) (hx₀ : 0 < x₀) :
    Nonempty (PositiveRegularityCutoffsV1 x₀) := by
  let χ : ContDiffBump x₀ := ⟨x₀/4, x₀/2, by linarith, by linarith⟩
  let η : ContDiffBump (7*x₀/8) := ⟨5*x₀/8, 3*x₀/4, by linarith, by linarith⟩
  let β : ContDiffBump (0 : ℝ) := ⟨3*x₀/2, 3*x₀, by linarith, by linarith⟩
  refine ⟨⟨χ, η, β, χ.contDiff, η.contDiff, β.contDiff,
      χ.hasCompactSupport, η.hasCompactSupport, β.hasCompactSupport, χ.eventuallyEq_one,
      ?_, ?_, ?_, ?_, ?_, fun x => ⟨η.nonneg, η.le_one⟩, fun x => ⟨β.nonneg, β.le_one⟩⟩⟩
  · intro x hx
    have h : x ∈ Function.support χ := hx
    rw [χ.support_eq, mem_ball, Real.dist_eq, abs_lt] at h
    change -(x₀/2) < x-x₀ ∧ x-x₀ < x₀/2 at h
    constructor <;> linarith [h.1,h.2]
  · intro x hx
    have h : x ∈ Function.support η := hx
    rw [η.support_eq, mem_ball, Real.dist_eq, abs_lt] at h
    change -(3*x₀/4) < x - 7*x₀/8 ∧ x - 7*x₀/8 < 3*x₀/4 at h
    linarith [h.1]
  · intro x h₁ h₂
    apply η.one_of_mem_closedBall
    rw [mem_closedBall, Real.dist_eq, abs_le]
    change -(5*x₀/8) ≤ x-7*x₀/8 ∧ x-7*x₀/8 ≤ 5*x₀/8
    constructor <;> linarith
  · intro x h₁ h₂
    apply β.one_of_mem_closedBall
    rwa [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg h₁]
  · intro x hx
    apply β.zero_of_le_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith : 0 ≤ x)]
    exact hx

