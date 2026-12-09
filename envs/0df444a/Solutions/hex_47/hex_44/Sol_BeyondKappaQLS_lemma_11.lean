-- Prove2me | solution 1 for BeyondKappaQLS.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-09T06:28:03.468096+00:00
-- url     : https://prove2.me/submissions/0bc8b60b-c377-4491-a483-c8632515910c

import Definitions.hex_57.hex_96.Def_BeyondKappaQLS_Dirichlet

set_option autoImplicit false

open Finset

open BeyondKappaQLS

private theorem sum_sin_symm (m : ℕ) (θ : ℝ) :
    (∑ k ∈ Icc (-(m : ℤ)) (m : ℤ), Real.sin (θ * (k : ℝ))) = 0 := by
  have heq :
      (∑ k ∈ Icc (-(m : ℤ)) (m : ℤ), Real.sin (θ * (k : ℝ))) =
      ∑ k ∈ Icc (-(m : ℤ)) (m : ℤ), -Real.sin (θ * (k : ℝ)) := by
    refine sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_Icc] at *
      omega
    · intro a _ b _ hab
      omega
    · intro b hb
      refine ⟨-b, ?_, neg_neg b⟩
      simp only [mem_Icc] at *
      omega
    · intro k _
      simp
  rw [sum_neg_distrib] at heq
  linarith

private theorem exp_zpow_re (θ : ℝ) (k : ℤ) :
    ((Complex.exp ((θ : ℂ) * Complex.I)) ^ k).re = Real.cos (θ * (k : ℝ)) := by
  rw [← Complex.exp_int_mul, ← mul_assoc, mul_comm (k : ℂ) (θ : ℂ),
    ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]

private theorem exp_zpow_im (θ : ℝ) (k : ℤ) :
    ((Complex.exp ((θ : ℂ) * Complex.I)) ^ k).im = Real.sin (θ * (k : ℝ)) := by
  rw [← Complex.exp_int_mul, ← mul_assoc, mul_comm (k : ℂ) (θ : ℂ),
    ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_im]

private theorem sum_cos_weighted (m : ℕ) (θ : ℝ) :
    Real.sin (θ / 2) * (∑ k ∈ Icc (-(m : ℤ)) (m : ℤ), Real.cos (θ * (k : ℝ))) =
      Real.sin ((2 * (m : ℝ) + 1) * θ / 2) := by
  rw [Int.Icc_eq_finset_map, sum_map]
  have hd : ((m : ℤ) + 1 - (-(m : ℤ))).toNat = 2 * m + 1 := by omega
  rw [hd]
  have hsum :
      (∑ i ∈ range (2 * m + 1),
        Real.cos (θ * (((Nat.castEmbedding.trans (addLeftEmbedding (-(m : ℤ)))) i : ℤ) : ℝ))) =
      ∑ i ∈ range (2 * m + 1), Real.cos (θ * (i : ℝ) + -(θ * (m : ℝ))) := by
    apply sum_congr rfl
    intro i _
    simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
    push_cast
    congr 1
    ring
  rw [hsum, Real.sin_mul_sum_cos]
  push_cast
  have harg : (2 * (m : ℝ) + 1 - 1) * θ / 2 + -(θ * (m : ℝ)) = 0 := by ring
  rw [harg, Real.cos_zero, mul_one]

theorem solution (m : ℕ) :
    (∀ θ : ℝ, (dirichletFn m (Complex.exp (θ * Complex.I))).im = 0) ∧
    dirichletFn m 1 = 1 ∧
    IsGreatest ((fun θ : ℝ => ‖dirichletFn m (Complex.exp (θ * Complex.I))‖) ''
      Set.Icc (-Real.pi) Real.pi) 1 ∧
    circleSup (dirichletFn m) = 1 ∧
    IsGreatest ((fun θ : ℝ => ‖dirichletFn m (Complex.exp (θ * Complex.I))‖ *
      |Real.sin (θ / 2)|) '' Set.Icc (-Real.pi) Real.pi) (1 / (2 * m + 1)) ∧
    gval (dirichletFn m) = 1 / (2 * m + 1) := by
  let d : ℝ := 2 * (m : ℝ) + 1
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : 1 ≤ d := by
    dsimp [d]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  let s := Icc (-(m : ℤ)) (m : ℤ)
  let q (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let T (θ : ℝ) : ℂ := ∑ k ∈ s, q θ ^ k
  have hcard : s.card = 2 * m + 1 := by dsimp [s]; rw [Int.card_Icc]; omega
  have hnormconst : ‖((d⁻¹ : ℝ) : ℂ)‖ = d⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hd.le)]
  have hD (θ : ℝ) : dirichletFn m (q θ) = ((d⁻¹ : ℝ) : ℂ) * T θ := by
    simp only [dirichletFn, T, s, d, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_natCast]
  have hTim (θ : ℝ) : (T θ).im = 0 := by
    simp only [T, s, q, Complex.im_sum, exp_zpow_im, sum_sin_symm]
  have him (θ : ℝ) : (dirichletFn m (q θ)).im = 0 := by
    rw [hD, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, hTim]
    ring
  have hone : dirichletFn m 1 = 1 := by
    unfold dirichletFn
    change (2 * (m : ℂ) + 1)⁻¹ * (∑ k ∈ s, (1 : ℂ) ^ k) = 1
    simp only [one_zpow, sum_const, nsmul_eq_mul, mul_one, hcard, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    have hc : (2 * (m : ℂ) + 1) ≠ 0 := by
      have : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
      simpa [d] using this
    exact inv_mul_cancel₀ hc
  have hnorm (θ : ℝ) : ‖dirichletFn m (q θ)‖ ≤ 1 := by
    rw [hD, norm_mul, hnormconst]
    have hb : ‖T θ‖ ≤ d := by
      calc
        ‖T θ‖ ≤ ∑ k ∈ s, ‖q θ ^ k‖ := norm_sum_le _ _
        _ = d := by
          simp [q, hcard, d, norm_zpow]
    calc
      d⁻¹ * ‖T θ‖ ≤ d⁻¹ * d := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hd.le)
      _ = 1 := inv_mul_cancel₀ hd.ne'
  have hTw (θ : ℝ) :
      Real.sin (θ / 2) * (T θ).re = Real.sin (d * θ / 2) := by
    simp only [T, s, q, Complex.re_sum, exp_zpow_re, d]
    exact sum_cos_weighted m θ
  have hw (θ : ℝ) :
      ‖dirichletFn m (q θ)‖ * |Real.sin (θ / 2)| = d⁻¹ * |Real.sin (d * θ / 2)| := by
    have hreal : (((T θ).re : ℝ) : ℂ) = T θ := by
      simpa only [hTim θ, Complex.ofReal_zero, zero_mul, add_zero] using Complex.re_add_im (T θ)
    have ha := congrArg abs (hTw θ)
    rw [abs_mul] at ha
    rw [hD, norm_mul, hnormconst, ← hreal, Complex.norm_real, Real.norm_eq_abs,
      mul_assoc, mul_comm |(T θ).re|, ha]
  have hfirst : IsGreatest ((fun θ : ℝ => ‖dirichletFn m (q θ)‖) ''
      Set.Icc (-Real.pi) Real.pi) 1 := by
    constructor
    · refine ⟨0, ⟨?_, Real.pi_pos.le⟩, ?_⟩
      · linarith [Real.pi_pos]
      · simp [q, hone]
    · rintro _ ⟨θ, _, rfl⟩
      exact hnorm θ
  have hsecond : IsGreatest ((fun θ : ℝ => ‖dirichletFn m (q θ)‖ *
      |Real.sin (θ / 2)|) '' Set.Icc (-Real.pi) Real.pi) (1 / d) := by
    constructor
    · have hp : 0 ≤ Real.pi / d := div_nonneg Real.pi_pos.le hd.le
      refine ⟨Real.pi / d, ⟨?_, ?_⟩, ?_⟩
      · linarith [Real.pi_pos]
      · apply (div_le_iff₀ hd).mpr
        nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hd1)]
      · change ‖dirichletFn m (q (Real.pi / d))‖ * |Real.sin ((Real.pi / d) / 2)| = 1 / d
        rw [hw, mul_div_cancel₀ _ hd.ne', Real.sin_pi_div_two, abs_one, mul_one, one_div]
    · rintro _ ⟨θ, _, rfl⟩
      change ‖dirichletFn m (q θ)‖ * |Real.sin (θ / 2)| ≤ 1 / d
      rw [hw, one_div]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (d * θ / 2)) (inv_nonneg.mpr hd.le)
  exact ⟨him, hone, hfirst, hfirst.csSup_eq, hsecond, hsecond.csSup_eq⟩


#print axioms solution
