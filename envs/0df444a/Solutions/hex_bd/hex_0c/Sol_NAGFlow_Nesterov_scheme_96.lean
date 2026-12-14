-- Prove2me | solution 1 for NAGFlow.Nesterov.scheme_96
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:58:54.643581+00:00
-- url     : https://prove2.me/submissions/1f78d129-1ec5-4151-9cc7-d1f4ce676150

import Mathlib
import Definitions.hex_81.hex_4e.Def_NAGFlow_Nesterov_Setting

open NAGFlow.Nesterov

private theorem quotient_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a d c : ℝ} {r s z t : V} (ha : 0 < a) (hd : 0 < d) (hc : 0 < c)
    (h : d • r - a • s = c • z - t) :
    (1 / a) • r = d⁻¹ • s ↔ z = (1 / c) • t := by
  rw [one_div, inv_smul_eq_iff₀ ha.ne', smul_comm a d⁻¹, eq_inv_smul_iff₀ hd.ne',
      one_div, eq_inv_smul_iff₀ hc.ne', ← sub_eq_zero, h, sub_eq_zero]

private theorem step_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {gradf : V → V} {μ a g d : ℝ} {x y v w : V}
    (ha : 0 < a) (hd : 0 < d) (hc : 0 < g + μ * a) :
    IsScheme96Step gradf μ a g d x y v w ↔
      d = (1 - a) * g + μ * a ∧
      y = (1 / (g + μ * a)) • ((a * g) • v + d • x) ∧
      w = (1 / d) • (((1 - a) * g) • v + a • (μ • y - gradf y)) := by
  have hg : (d - g) / a = μ - g ↔ d = (1 - a) * g + μ * a := by
    rw [div_eq_iff ha.ne']
    constructor <;> intro h <;> linarith
  have hy (he : d = (1 - a) * g + μ * a) :
      (1 / a) • (y - x) = (g / d) • (v - y) ↔
      y = (1 / (g + μ * a)) • ((a * g) • v + d • x) := by
    rw [div_eq_inv_mul g d, ← smul_smul]
    apply quotient_iff ha hd hc
    rw [he]
    module
  have hv (he : d = (1 - a) * g + μ * a) :
      (1 / a) • (w - v) = (μ / d) • (y - v) - (1 / d) • gradf y ↔
      w = (1 / d) • (((1 - a) * g) • v + a • (μ • y - gradf y)) := by
    conv_lhs => rw [div_eq_inv_mul μ d, ← smul_smul, one_div d, ← smul_sub]
    apply quotient_iff ha hd hd
    rw [he]
    module
  constructor
  · intro h
    have he := hg.mp h.gamma_eq
    exact ⟨he, (hy he).mp h.y_eq, (hv he).mp h.v_eq⟩
  · rintro ⟨he, ey, ev⟩
    exact ⟨hg.mpr he, (hy he).mpr ey, (hv he).mpr ev⟩

theorem solution {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f : V → ℝ) (gradf : V → V) (μ L : ℝ) (hμ : 0 ≤ μ) (hμL : μ ≤ L) (hL : 0 < L)
    (α γ : ℕ → ℝ) (x y v : ℕ → V) :
    IsNAGRun f gradf μ L α γ x y v ↔
      (0 < γ 0 ∧ (∀ k, 0 < α k) ∧ (∀ k, L * α k ^ 2 = γ (k + 1)) ∧
        (∀ k, IsScheme96Step gradf μ (α k) (γ k) (γ (k + 1)) (x k) (y k) (v k) (v (k + 1))) ∧
        (∀ k, f (x (k + 1)) ≤ f (y k) - 1 / (2 * L) * ‖gradf (y k)‖ ^ 2)) := by
  have positive (h0 : 0 < γ 0) (ha : ∀ k, 0 < α k)
      (hs : ∀ k, L * α k ^ 2 = γ (k + 1)) (k : ℕ) : 0 < γ k := by
    cases k with
    | zero => exact h0
    | succ k => rw [← hs k]; exact mul_pos hL (pow_pos (ha k) 2)
  constructor
  · intro h
    have hs (k : ℕ) := (h.alpha_eq k).trans (h.gamma_eq k).symm
    have hp := positive h.gamma0_pos h.alpha_pos hs
    refine ⟨h.gamma0_pos, h.alpha_pos, hs, ?_, h.x_desc⟩
    intro k
    apply (step_iff (h.alpha_pos k) (hp (k + 1))
      (add_pos_of_pos_of_nonneg (hp k) (mul_nonneg hμ (h.alpha_pos k).le))).mpr
    exact ⟨h.gamma_eq k, h.y_eq k, h.v_eq k⟩
  · rintro ⟨h0, ha, hs, hstep, hx⟩
    have hp := positive h0 ha hs
    have he (k : ℕ) := (step_iff (ha k) (hp (k + 1))
      (add_pos_of_pos_of_nonneg (hp k) (mul_nonneg hμ (ha k).le))).mp (hstep k)
    exact ⟨h0, ha, fun k => (hs k).trans (he k).1, fun k => (he k).1,
      fun k => (he k).2.1, hx, fun k => (he k).2.2⟩
