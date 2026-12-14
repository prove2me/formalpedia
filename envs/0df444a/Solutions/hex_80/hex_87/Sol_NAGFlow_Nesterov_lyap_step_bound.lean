-- Prove2me | solution 1 for NAGFlow.Nesterov.lyap_step_bound
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:33.989754+00:00
-- url     : https://prove2.me/submissions/7f5e054d-6f55-41b9-8e94-02bcdb919cb2

import Mathlib
import Definitions.hex_81.hex_4e.Def_NAGFlow_Nesterov_Setting

open NAGFlow.Nesterov

private lemma weighted_sq_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (z u w : V) {b c h : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : h = b + c)
    (hz : h • z = b • u + c • w) :
    h / 2 * ‖z‖ ^ 2 ≤ b / 2 * ‖u‖ ^ 2 + c / 2 * ‖w‖ ^ 2 := by
  have hi := congrArg (fun t => inner ℝ z t) hz
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hi
  have hu := mul_nonneg hb (sq_nonneg ‖z - u‖)
  have hw := mul_nonneg hc (sq_nonneg ‖z - w‖)
  rw [norm_sub_sq_real] at hu hw
  rw [hs] at hi ⊢
  linarith only [hi, hu, hw]

private lemma shifted_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (z g : V) (a : ℝ) {h : ℝ} (hp : 0 < h) :
    h / 2 * ‖z - (a / h) • g‖ ^ 2 =
      h / 2 * ‖z‖ ^ 2 + inner ℝ g ((-a) • z) + a ^ 2 / (2 * h) * ‖g‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_smul_right, real_inner_comm g z,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

theorem solution {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V]
    (f : V → ℝ) (gradf : V → V) (μ L : ℝ) (hf : NAGFlow.PredCorr.IsS11 f gradf μ L)
    (xstar : V) (hxstar : ∀ z, f xstar ≤ f z)
    (α γ : ℕ → ℝ) (x y v : ℕ → V) (hrun : IsNAGRun f gradf μ L α γ x y v) (k : ℕ) :
    lyap f xstar x v γ (k + 1) - (1 - α k) * lyap f xstar x v γ k ≤
      f (x (k + 1)) - f (y k) + α k ^ 2 / (2 * γ (k + 1)) * ‖gradf (y k)‖ ^ 2 := by
  have hγ : ∀ i, 0 < γ i := by
    intro i
    cases i with
    | zero => exact hrun.gamma0_pos
    | succ j =>
      rw [hrun.gamma_eq j, ← hrun.alpha_eq j]
      exact mul_pos hf.L_pos (pow_pos (hrun.alpha_pos j) 2)
  have ha := hrun.alpha_pos k
  have h1 : 0 ≤ 1 - α k := by
    by_contra! hn
    have hlt : μ * α k < L * α k ^ 2 := by
      rw [sq, ← mul_assoc]
      exact mul_lt_mul_of_pos_right (hf.mu_le_L.trans_lt (by nlinarith only [hn, hf.L_pos])) ha
    linarith only [hrun.alpha_eq k, hlt, mul_neg_of_neg_of_pos hn (hγ k)]
  have hc := mul_nonneg hf.mu_nonneg ha.le
  -- Removing the gradient step leaves a weighted average of the old displacements.
  let z := v (k + 1) - xstar + (α k / γ (k + 1)) • gradf (y k)
  have hz : γ (k + 1) • z =
      ((1 - α k) * γ k) • (v k - xstar) + (μ * α k) • (y k - xstar) := by
    dsimp only [z]
    rw [smul_add, smul_sub, hrun.v_eq k, one_div, smul_inv_smul₀ (hγ (k + 1)).ne',
      smul_smul, mul_div_cancel₀ _ (hγ (k + 1)).ne', hrun.gamma_eq k]
    module
  have hm := weighted_sq_bound z (v k - xstar) (y k - xstar)
    (mul_nonneg h1 (hγ k).le) hc (hrun.gamma_eq k) hz
  rw [norm_sub_rev (y k) xstar] at hm
  -- The interpolation rule turns the cross term into the two convexity terms.
  have hy : (γ k + μ * α k) • y k = (α k * γ k) • v k + γ (k + 1) • x k := by
    rw [hrun.y_eq k, one_div, smul_inv_smul₀ (add_pos_of_pos_of_nonneg (hγ k) hc).ne']
  have hxy : γ (k + 1) • (x k - y k) = (α k * γ k) • (y k - v k) := by
    calc
      _ = γ (k + 1) • x k + (α k * γ k) • y k - (γ k + μ * α k) • y k := by
        rw [hrun.gamma_eq k]
        module
      _ = _ := by rw [hy]; module
  have hcross : (-α k) • z = (1 - α k) • (x k - y k) + α k • (xstar - y k) := by
    apply (smul_right_inj (hγ (k + 1)).ne').mp
    rw [smul_comm (γ (k + 1)) (-α k), hz, smul_add (γ (k + 1)),
      smul_comm (γ (k + 1)) (1 - α k), hxy, hrun.gamma_eq k]
    module
  have he := shifted_sq z (gradf (y k)) (α k) (hγ (k + 1))
  rw [show z - (α k / γ (k + 1)) • gradf (y k) = v (k + 1) - xstar from
    add_sub_cancel_right _ _, hcross, inner_add_right, real_inner_smul_right,
    real_inner_smul_right] at he
  have hx := mul_le_mul_of_nonneg_left
    ((mul_nonneg (div_nonneg hf.mu_nonneg zero_le_two) (sq_nonneg ‖x k - y k‖)).trans
      (hf.mu_convex (x k) (y k))) h1
  have hs := mul_le_mul_of_nonneg_left (hf.mu_convex xstar (y k)) ha.le
  unfold lyap
  linarith only [he, hm, hx, hs]
