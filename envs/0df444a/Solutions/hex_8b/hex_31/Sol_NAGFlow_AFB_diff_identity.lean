-- Prove2me | solution 1 for NAGFlow.AFB.diff_identity
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:41:37.827086+00:00
-- url     : https://prove2.me/submissions/fb3dd138-8a74-4861-b96d-893f9281bce1

import Mathlib
import Definitions.hex_e4.hex_4f.Def_NAGFlow_AFB_Setting

open NAGFlow.AFB

theorem solution {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (h : V → ℝ) (gradh : V → V) (g : V → ℝ) (D Q : Set V) (μ L : ℝ)
    (hprob : IsAFBProblem h gradh g D Q μ L)
    (α γ : ℕ → ℝ) (x y w v : ℕ → V) (hrun : IsAFBRun gradh g D Q μ L α γ x y w v)
    (xstar : V) (hxstar : IsMinimizer h g D Q xstar) :
    ∀ k : ℕ, lyap h g xstar x v γ (k + 1) - lyap h g xstar x v γ k =
      fObj h g (x (k + 1)) - fObj h g (x k) +
        α k / 2 * (μ - γ (k + 1)) * ‖v (k + 1) - xstar‖ ^ 2 +
        γ k * inner ℝ (v (k + 1) - v k) (v (k + 1) - xstar) -
        γ k / 2 * ‖v (k + 1) - v k‖ ^ 2 := by
  intro k
  have hden : 1 + α k ≠ 0 := ne_of_gt (add_pos zero_lt_one (hrun.alpha_pos k))
  have hγ := (eq_div_iff hden).mp (hrun.gamma_eq k)
  have hnorm := norm_sub_sq_real (v (k + 1) - xstar) (v (k + 1) - v k)
  rw [sub_sub_sub_cancel_left, real_inner_comm] at hnorm
  unfold lyap
  rw [hnorm]
  linear_combination ‖v (k + 1) - xstar‖ ^ 2 / 2 * hγ
