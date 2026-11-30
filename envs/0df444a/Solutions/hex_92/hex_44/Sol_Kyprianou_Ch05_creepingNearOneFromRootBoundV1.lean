-- Prove2me | solution 1 for Kyprianou.Ch05.creepingNearOneFromRootBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:08:54.887136+00:00
-- url     : https://prove2.me/submissions/998ec247-6208-48f8-a1f9-0ac2073a609c

import Mathlib
open MeasureTheory Set Filter ProbabilityTheory Topology
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- The high root H satisfies H(1-H)=1-p(x) and H is at least one half. Therefore 1-H is bounded by twice the deficiency, giving the right limit. -/
theorem solution
    (p : ℝ → ℝ)
    (hBound : ∀ t : ℝ, 0 < t → p t ≤ 1)
    (hNear : ∀ δ : ℝ, 0 < δ → ∀ c : ℝ, c < 1 →
      ∃ h ∈ Ioo (0 : ℝ) δ, c < p h)
    (hHigh : ∀ x : ℝ, 0 < x → 3/4 < p x →
      ∀ y : ℝ, 0 < y → y ≤ x → 1/2 + Real.sqrt (p x-3/4) ≤ p y) :
    Tendsto p (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 1) := by
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  let c := 1 - min (ε/2) (1/4)
  have hmin : 0 < min (ε/2) (1/4 : ℝ) := by positivity
  obtain ⟨x,hx,hcx⟩ := hNear 1 zero_lt_one c (by dsimp [c]; linarith)
  have hxHigh : 3/4 < p x := by
    dsimp [c] at hcx
    linarith [min_le_right (ε/2) (1/4 : ℝ)]
  let H := 1/2 + Real.sqrt (p x-3/4)
  have hHlo : 1/2 ≤ H := by dsimp [H]; linarith [Real.sqrt_nonneg (p x-3/4)]
  have hHhi : H ≤ 1 := (hHigh x hx.1 hxHigh x hx.1 le_rfl).trans (hBound x hx.1)
  have hs := Real.sq_sqrt (show 0 ≤ p x-3/4 by linarith)
  have hq : H * (1-H) = 1-p x := by dsimp [H]; nlinarith
  have hgap : 1-H ≤ 2*(1-p x) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hHlo) (sub_nonneg.mpr hHhi)]
  have hεgap : 2*(1-p x) < ε := by
    dsimp [c] at hcx
    linarith [min_le_left (ε/2) (1/4 : ℝ)]
  refine ⟨x,hx.1,?_⟩
  intro y hy hdy
  have hypos : 0 < y := hy
  have hyx : y ≤ x := by
    rw [Real.dist_eq,sub_zero,abs_of_pos hypos] at hdy
    exact hdy.le
  have hpy : H ≤ p y := hHigh x hx.1 hxHigh y hypos hyx
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (hBound y hypos))]
  linarith

