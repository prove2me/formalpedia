-- Prove2me | solution 1 for TwoQubitBinegativity.footnote_16
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-13T01:17:57.871531+00:00
-- url     : https://prove2.me/submissions/21c042e1-cb7a-4f30-acfa-6e61b6c0e01e

import Mathlib

open scoped Matrix ComplexOrder

theorem w14_TwoQubitBinegativity_footnote_16_key (a d p s b1 b2 q1 q2 : ℝ) (ha : 0 < a) (hd : 0 < d)
    (hp : 0 < p) (hs : 0 < s) (h1 : a * d - (b1 ^ 2 + b2 ^ 2) = 1)
    (h2 : p * s - (q1 ^ 2 + q2 ^ 2) = 1) :
    0 ≤ (a * p - d * s) ^ 2 + 4 * (a * p + d * s) * (b1 * q1) + 4 * (a * d) * q1 ^ 2
      + 4 * (p * s) * b1 ^ 2 := by
  have hu : 0 < a * p := mul_pos ha hp
  have hv : 0 < d * s := mul_pos hd hs
  set g := Real.sqrt ((a * p) * (d * s)) with hg
  have hg0 : 0 ≤ g := Real.sqrt_nonneg _
  have hg2 : g ^ 2 = (a * d) * (p * s) := by
    rw [hg, Real.sq_sqrt (mul_pos hu hv).le]; ring
  set A := a * d with hA
  set P := p * s with hP
  have hA1 : 1 + b1 ^ 2 ≤ A := by nlinarith [sq_nonneg b2]
  have hP1 : 1 + q1 ^ 2 ≤ P := by nlinarith [sq_nonneg q2]
  set m := b1 * q1 with hm
  have hmg : |m| ≤ g := by
    apply abs_le_of_sq_le_sq _ hg0
    rw [hg2, hm]
    nlinarith [sq_nonneg b1, sq_nonneg q1, mul_nonneg (sq_nonneg b1) (sq_nonneg q1)]
  set w := A * q1 ^ 2 + P * b1 ^ 2 with hw
  have hw0 : 0 ≤ w := by
    have : 0 ≤ A := by nlinarith [sq_nonneg b1]
    have : 0 ≤ P := by nlinarith [sq_nonneg q1]
    positivity
  have hwm : 2 * g * |m| ≤ w := by
    have h0 : 0 ≤ 2 * g * |m| := by positivity
    apply le_of_sq_le_sq _ hw0
    · have : (2 * g * |m|) ^ 2 = 4 * (A * P) * (b1 * q1) ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs, hg2]; ring
      rw [this, hw]
      nlinarith [sq_nonneg (A * q1 ^ 2 - P * b1 ^ 2)]
  have huv : 2 * g ≤ a * p + d * s := by
    apply le_of_sq_le_sq _ (by positivity)
    have : (2 * g) ^ 2 = 4 * ((a * p) * (d * s)) := by
      rw [mul_pow, hg2, hA, hP]; ring
    rw [this]
    nlinarith [sq_nonneg (a * p - d * s)]
  have hmm : -|m| ≤ m := neg_abs_le m
  have e1 : (a * p - d * s) ^ 2 = (a * p + d * s) ^ 2 - 4 * g ^ 2 := by
    rw [hg2, hA, hP]; ring
  have e2 : 0 ≤ (a * p + d * s - 2 * g) * (a * p + d * s + 2 * g - 4 * |m|) :=
    mul_nonneg (by linarith) (by linarith)
  have e3 : 4 * (a * p + d * s) * m ≥ - (4 * (a * p + d * s) * |m|) := by
    nlinarith [add_pos hu hv]
  nlinarith

theorem solution (H₁ H₂ : Matrix (Fin 2) (Fin 2) ℂ) (h₁ : H₁.PosDef) (h₂ : H₂.PosDef)
    (hd₁ : H₁.det = 1) (hd₂ : H₂.det = 1) :
    ((H₁ * H₂) * (H₁ * H₂).map star).trace.im = 0 ∧
      2 ≤ ((H₁ * H₂) * (H₁ * H₂).map star).trace.re := by
  have a0 := h₁.diag_pos (i := 0)
  have d0 := h₁.diag_pos (i := 1)
  have p0 := h₂.diag_pos (i := 0)
  have s0 := h₂.diag_pos (i := 1)
  have hb : H₁ 1 0 = star (H₁ 0 1) := by
    have := congrFun (congrFun h₁.isHermitian 1) 0; simpa using this.symm
  have hq : H₂ 1 0 = star (H₂ 0 1) := by
    have := congrFun (congrFun h₂.isHermitian 1) 0; simpa using this.symm
  rw [Matrix.det_fin_two] at hd₁ hd₂
  rw [Complex.lt_def] at a0 d0 p0 s0
  simp only [Complex.zero_re, Complex.zero_im] at a0 d0 p0 s0
  obtain ⟨a, ha⟩ : ∃ a : ℝ, H₁ 0 0 = a := ⟨_, Complex.ext rfl (by simpa using a0.2.symm)⟩
  obtain ⟨d, hd⟩ : ∃ a : ℝ, H₁ 1 1 = a := ⟨_, Complex.ext rfl (by simpa using d0.2.symm)⟩
  obtain ⟨p, hp⟩ : ∃ a : ℝ, H₂ 0 0 = a := ⟨_, Complex.ext rfl (by simpa using p0.2.symm)⟩
  obtain ⟨s, hs⟩ : ∃ a : ℝ, H₂ 1 1 = a := ⟨_, Complex.ext rfl (by simpa using s0.2.symm)⟩
  obtain ⟨b1, b2, hb'⟩ : ∃ x y : ℝ, H₁ 0 1 = ⟨x, y⟩ := ⟨_, _, rfl⟩
  obtain ⟨q1, q2, hq'⟩ : ∃ x y : ℝ, H₂ 0 1 = ⟨x, y⟩ := ⟨_, _, rfl⟩
  rw [ha, hd, hb, hb'] at hd₁
  rw [hp, hs, hq, hq'] at hd₂
  rw [ha] at a0; rw [hd] at d0; rw [hp] at p0; rw [hs] at s0
  have k1 := congrArg Complex.re hd₁
  have k2 := congrArg Complex.re hd₂
  simp at k1 k2 a0 d0 p0 s0
  have key := w14_TwoQubitBinegativity_footnote_16_key a d p s b1 b2 q1 q2 a0 d0 p0 s0
    (by linarith) (by linarith)
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
    ha, hd, hp, hs, hb, hq, hb', hq']
  constructor
  · simp; ring
  · simp
    nlinarith [key]
