-- Prove2me | solution 1 for NAGFlow.GradCorr.lyap_succ_bound
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:32.765741+00:00
-- url     : https://prove2.me/submissions/c6e3766c-ec75-45f3-85d5-a0c511a4da4d

import Mathlib
import Definitions.hex_fd.hex_0b.Def_NAGFlow_GradCorr_Setting

open NAGFlow.GradCorr NAGFlow.PredCorr

private lemma quadratic_upper {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {f : V → ℝ} {g : V → V} {μ L : ℝ}
    (hf : IsS11 f g μ L) (a d : V) :
    f (a + d) ≤ f a + inner ℝ (g a) d + L / 2 * ‖d‖ ^ 2 := by
  let p := fun t : ℝ => a + t • d
  let R := fun t : ℝ => f (p t) - t * inner ℝ (g a) d - t ^ 2 * (L / 2 * ‖d‖ ^ 2)
  let R' := fun t : ℝ =>
    inner ℝ (g (p t)) d - inner ℝ (g a) d - 2 * t * (L / 2 * ‖d‖ ^ 2)
  have hR (t : ℝ) : HasDerivAt R (R' t) t := by
    have hp : HasDerivAt p d t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add a
    have hfp : HasDerivAt (fun s => f (p s)) (inner ℝ (g (p t)) d) t :=
      (hf.hasGrad (p t)).hasFDerivAt.comp_hasDerivAt t hp
    simpa [R, R'] using!
      (hfp.sub ((hasDerivAt_id' t).mul_const (inner ℝ (g a) d))).sub
        (((hasDerivAt_id' t).fun_pow 2).mul_const (L / 2 * ‖d‖ ^ 2))
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope R R' (zero_lt_one : (0 : ℝ) < 1)
    (fun s _ => (hR s).continuousAt.continuousWithinAt) (fun s _ => hR s)
  have hb : R' t ≤ 0 := by
    dsimp only [R']
    rw [sub_nonpos, ← inner_sub_left]
    calc
      _ ≤ ‖g (p t) - g a‖ * ‖d‖ := real_inner_le_norm _ _
      _ ≤ L * ‖p t - a‖ * ‖d‖ :=
        mul_le_mul_of_nonneg_right (hf.grad_lip _ _) (norm_nonneg _)
      _ = _ := by
        simp only [p, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
        ring
  rw [he] at hb
  simp [R, p] at hb
  linarith only [hb]

theorem solution {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (f : V → ℝ) (gradf : V → V) (μ L : ℝ) (hf : NAGFlow.PredCorr.IsS11 f gradf μ L)
    (xstar : V) (hxstar : ∀ y, f xstar ≤ f y)
    (α γ : ℕ → ℝ) (hγ : NAGFlow.PredCorr.IsGammaRun μ α γ)
    (x y v : ℕ → V) (hrun : IsGCRun gradf μ L α γ x y v) (k : ℕ) :
    NAGFlow.PredCorr.lyap f xstar x v γ (k + 1) ≤
      NAGFlow.PredCorr.lyapHat f xstar y v γ k - 1 / (2 * L) * ‖gradf (y k)‖ ^ 2 := by
  -- The reference value and the kinetic term are the same on both sides.
  clear hxstar hγ
  have h := quadratic_upper hf (y k) (x (k + 1) - y k)
  rw [add_sub_cancel, hrun.x_eq k, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr hf.L_pos)] at h
  have hL := hf.L_pos
  have hd : f (x (k + 1)) ≤ f (y k) - 1 / (2 * L) * ‖gradf (y k)‖ ^ 2 := by
    refine h.trans_eq ?_
    field_simp
    ring
  unfold lyap lyapHat lyapPt
  linarith only [hd]
