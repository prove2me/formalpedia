-- Prove2me | solution 1 for Noba2021.Bridges.renewalBarrierCycleValues
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:30:05.001912+00:00
-- url     : https://prove2.me/submissions/7c6d3954-d094-47f6-957f-78384f1fb372

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem solution (α β θ : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hβ' : β < 1)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (L R : ℕ → ℝ)
    (hL0 : L 0 = α) (hR : ∀ n, R n = β*L n) (hL : ∀ n, L (n+1) = θ*R n) :
    Summable L ∧ Summable R ∧
    (∑' n, L n) = α/(1-β*θ) ∧ (∑' n, R n) = α*β/(1-β*θ) := by
  have hnon : 0 ≤ β*θ := mul_nonneg hβ hθ
  have hlt : β*θ < 1 := (mul_le_of_le_one_right hβ hθ').trans_lt hβ'
  have habs : |β*θ| < 1 := by rwa [abs_of_nonneg hnon]
  have eL (n : ℕ) : L n = α*(β*θ)^n := by
    induction n with
    | zero => simpa only [pow_zero,mul_one] using hL0
    | succ n ih =>
      rw [hL,hR,ih,pow_succ]
      ring
  have eR (n : ℕ) : R n = (α*β)*(β*θ)^n := by
    rw [hR,eL]
    ring
  have hg := hasSum_geometric_of_abs_lt_one habs
  have hLs : HasSum L (α*(1-β*θ)⁻¹) := by
    rw [show L = (fun n => α*(β*θ)^n) from funext eL]
    exact HasSum.mul_left α hg
  have hRs : HasSum R ((α*β)*(1-β*θ)⁻¹) := by
    rw [show R = (fun n => (α*β)*(β*θ)^n) from funext eR]
    exact HasSum.mul_left (α*β) hg
  exact ⟨hLs.summable,hRs.summable,by simpa only [div_eq_mul_inv] using hLs.tsum_eq,
    by simpa only [div_eq_mul_inv] using hRs.tsum_eq⟩
