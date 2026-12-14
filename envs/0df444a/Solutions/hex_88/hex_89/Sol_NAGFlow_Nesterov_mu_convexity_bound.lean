-- Prove2me | solution 1 for NAGFlow.Nesterov.mu_convexity_bound
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:35.131684+00:00
-- url     : https://prove2.me/submissions/84c2e726-30dc-4d7b-8bb3-4e4fd6a25b4e

import Mathlib
import Definitions.hex_81.hex_4e.Def_NAGFlow_Nesterov_Setting

open NAGFlow.Nesterov

private lemma weighted_sq_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p q d : ℝ} {u w t : V} (hp : 0 ≤ p) (hq : 0 ≤ q) (hd : d = p + q)
    (ht : d • t = p • u + q • w) :
    d * ‖t‖ ^ 2 ≤ p * ‖u‖ ^ 2 + q * ‖w‖ ^ 2 := by
  have hi := congrArg (inner ℝ t) ht
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hi
  have hu := mul_nonneg hp (sq_nonneg ‖t - u‖)
  have hw := mul_nonneg hq (sq_nonneg ‖t - w‖)
  rw [norm_sub_sq_real] at hu hw
  linarith only [hi, hu, hw, congrArg (· * ‖t‖ ^ 2) hd]

private lemma shifted_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (t g : V) (a d : ℝ) (hd : 0 < d) :
    d / 2 * ‖t - (a / d) • g‖ ^ 2 =
      d / 2 * ‖t‖ ^ 2 - a * inner ℝ g t + a ^ 2 / (2 * d) * ‖g‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm g t,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp

private lemma velocity_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x y v v' z g : V) (a c d μ : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1) (hc : 0 < c) (hd : 0 < d) (hm : 0 ≤ μ)
    (he : d = (1 - a) * c + μ * a)
    (hy : (c + μ * a) • y = (a * c) • v + d • x)
    (hv : d • v' = ((1 - a) * c) • v + a • (μ • y - g)) :
    d / 2 * ‖v' - z‖ ^ 2 - c / 2 * (1 - a) * ‖v - z‖ ^ 2 ≤
      a * (inner ℝ g (z - y) + μ / 2 * ‖z - y‖ ^ 2) +
      (1 - a) * inner ℝ g (x - y) + a ^ 2 / (2 * d) * ‖g‖ ^ 2 := by
  let t := v' - z + (a / d) • g
  have ht : d • t = ((1 - a) * c) • (v - z) + (μ * a) • (y - z) := by
    unfold t
    rw [smul_add, smul_sub, hv, smul_smul, mul_div_cancel₀ _ hd.ne', he]
    module
  have havg := weighted_sq_bound (mul_nonneg (sub_nonneg.mpr ha') hc.le)
    (mul_nonneg hm ha.le) he ht
  rw [norm_sub_rev y z] at havg
  have ht' : a • t = -(a • (z - y)) - (1 - a) • (x - y) := by
    apply (smul_right_inj hd.ne').mp
    rw [smul_comm d a, ht]
    rw [he] at hy ⊢
    linear_combination (norm := module) -(1 - a) • hy
  have hlin := congrArg (inner ℝ g) ht'
  rw [real_inner_smul_right, inner_sub_right, inner_neg_right, real_inner_smul_right,
    real_inner_smul_right] at hlin
  have hs := shifted_sq t g a d hd
  rw [show t - (a / d) • g = v' - z from add_sub_cancel_right _ _] at hs
  linarith only [hs, hlin, havg]

theorem solution {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V]
    (f : V → ℝ) (gradf : V → V) (μ L : ℝ) (hf : NAGFlow.PredCorr.IsS11 f gradf μ L)
    (xstar : V) (hxstar : ∀ z, f xstar ≤ f z)
    (α γ : ℕ → ℝ) (x y v : ℕ → V) (hrun : IsNAGRun f gradf μ L α γ x y v) (k : ℕ) :
    γ (k + 1) / 2 * ‖v (k + 1) - xstar‖ ^ 2 - γ k / 2 * (1 - α k) * ‖v k - xstar‖ ^ 2 ≤
      α k * (f xstar - f (y k)) + (1 - α k) * (f (x k) - f (y k))
        + α k ^ 2 / (2 * γ (k + 1)) * ‖gradf (y k)‖ ^ 2 := by
  have hγ : ∀ i, 0 < γ i := by
    rintro (_ | i)
    · exact hrun.gamma0_pos
    · rw [hrun.gamma_eq, ← hrun.alpha_eq]
      exact mul_pos hf.L_pos (pow_pos (hrun.alpha_pos i) _)
  have ha := hrun.alpha_pos k
  have ha' : α k ≤ 1 := by
    by_contra! h
    have hpos := sub_pos.mpr h
    linarith only [hrun.alpha_eq k, mul_pos (mul_pos hf.L_pos ha) hpos,
      mul_nonneg (sub_nonneg.mpr hf.mu_le_L) ha.le, mul_pos hpos (hγ k)]
  have hden := add_pos_of_pos_of_nonneg (hγ k) (mul_nonneg hf.mu_nonneg ha.le)
  refine (velocity_bound (x k) (y k) (v k) (v (k + 1)) xstar (gradf (y k))
    (α k) (γ k) (γ (k + 1)) μ ha ha' (hγ k) (hγ (k + 1)) hf.mu_nonneg
    (hrun.gamma_eq k) ?_ ?_).trans ?_
  · rw [hrun.y_eq k, one_div, smul_inv_smul₀ hden.ne']
  · rw [hrun.v_eq k, one_div, smul_inv_smul₀ (hγ (k + 1)).ne']
  · refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ ha.le)
      (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ha'))) le_rfl
    · linarith only [hf.mu_convex xstar (y k)]
    · linarith only [hf.mu_convex (x k) (y k),
        mul_nonneg (div_nonneg hf.mu_nonneg zero_le_two) (sq_nonneg ‖x k - y k‖)]
