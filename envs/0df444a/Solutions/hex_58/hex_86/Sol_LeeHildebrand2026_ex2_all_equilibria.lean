-- Prove2me | solution 1 for LeeHildebrand2026.ex2_all_equilibria
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:05:55.026951+00:00
-- url     : https://prove2.me/submissions/f0f7270d-33ca-4e9c-91a6-b6224f8471ca

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib

open LeeHildebrand2026

private lemma sum3 {p : Fin 3 → ℝ} (hp : IsMixed p) :
    p 0 + p 1 + p 2 = 1 := by
  simpa only [Fin.sum_univ_three] using hp.2

private lemma mixedVec (a b c : ℝ) :
    IsMixed ![a, b, c] ↔ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 := by
  simp [IsMixed, Fin.sum_univ_three, Fin.forall_fin_succ, and_assoc]

private lemma eqVec {p : Fin 3 → ℝ} {a b c : ℝ}
    (h0 : p 0 = a) (h1 : p 1 = b) (h2 : p 2 = c) : p = ![a, b, c] := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma payA (p : Fin 3 → ℝ) {y : Fin 3 → ℝ} (hy : IsMixed y) :
    payoff ex2A p y = p 1 * (6 * y 1 - 5) + p 2 * (5 * y 2 - 3) := by
  simp [payoff, ex2A, Fin.sum_univ_three]
  rw [show y 0 = 1 - y 1 - y 2 by linarith only [sum3 hy]]
  ring

private lemma payB {x : Fin 3 → ℝ} (hx : IsMixed x) (p : Fin 3 → ℝ) :
    payoff ex2B x p = p 1 * (3 - 7 * x 1) + p 2 * (2 + 7 * x 2) := by
  simp [payoff, ex2B, Fin.sum_univ_three]
  rw [show x 0 = 1 - x 1 - x 2 by linarith only [sum3 hx]]
  ring

-- A best response when the three pure payoffs are 0, u and v.
private def Best (p : Fin 3 → ℝ) (u v : ℝ) : Prop :=
  ∀ q : Fin 3 → ℝ, IsMixed q → q 1 * u + q 2 * v ≤ p 1 * u + p 2 * v

private lemma nash3 (x y : Fin 3 → ℝ) :
    IsNash ex2A ex2B x y ↔ IsMixed x ∧ IsMixed y ∧
      Best x (6 * y 1 - 5) (5 * y 2 - 3) ∧ Best y (3 - 7 * x 1) (2 + 7 * x 2) := by
  unfold IsNash
  refine and_congr_right fun hx => and_congr_right fun hy => ?_
  simp only [payA _ hy, payB hx, Best]

private lemma support_best {p : Fin 3 → ℝ} {u v : ℝ} (hp : IsMixed p) (h : Best p u v) :
    ∃ t : ℝ, 0 ≤ t ∧ u ≤ t ∧ v ≤ t ∧
      (p 0 = 0 ∨ t = 0) ∧ (p 1 = 0 ∨ t = u) ∧ (p 2 = 0 ∨ t = v) := by
  let t := p 1 * u + p 2 * v
  have h0 : 0 ≤ t := by
    simpa [t] using h ![1, 0, 0] (by norm_num [mixedVec])
  have h1 : u ≤ t := by
    simpa [t] using h ![0, 1, 0] (by norm_num [mixedVec])
  have h2 : v ≤ t := by
    simpa [t] using h ![0, 0, 1] (by norm_num [mixedVec])
  -- The weighted payoff gaps are nonnegative and sum to zero.
  have hs : p 0 * t + p 1 * (t - u) + p 2 * (t - v) = 0 := by
    calc
      _ = (p 0 + p 1 + p 2) * t - (p 1 * u + p 2 * v) := by ring
      _ = 0 := by rw [sum3 hp, one_mul]; exact sub_self t
  have g0 := mul_nonneg (hp.1 0) h0
  have g1 := mul_nonneg (hp.1 1) (sub_nonneg.mpr h1)
  have g2 := mul_nonneg (hp.1 2) (sub_nonneg.mpr h2)
  have e0 : p 0 * t = 0 := by linarith only [hs, g0, g1, g2]
  have e1 : p 1 * (t - u) = 0 := by linarith only [hs, g0, g1, g2]
  have e2 : p 2 * (t - v) = 0 := by linarith only [hs, g0, g1, g2]
  exact ⟨t, h0, h1, h2, mul_eq_zero.mp e0, (mul_eq_zero.mp e1).imp_right sub_eq_zero.mp,
    (mul_eq_zero.mp e2).imp_right sub_eq_zero.mp⟩

theorem solution (x y : Fin 3 → ℝ) :
    IsNash ex2A ex2B x y ↔
      (x = ![0, 0, 1] ∧ y = ![0, 0, 1]) ∨
      (x = ![6/7, 1/7, 0] ∧ y = ![0, 5/6, 1/6]) ∨
      (x = ![6/7, 0, 1/7] ∧ y = ![0, 2/5, 3/5]) := by
  rw [nash3]
  constructor
  · rintro ⟨hx, hy, ha, hb⟩
    obtain ⟨r, _, hr1, hr2, hx0, hx1, hx2⟩ := support_best hx ha
    obtain ⟨s, _, _, hs2, hy0, hy1, hy2⟩ := support_best hy hb
    have sx := sum3 hx
    have sy := sum3 hy
    have y0 := hy0.resolve_right (by linarith only [hs2, hx.1 2])
    by_cases y1 : y 1 = 0
    · have x0 := hx0.resolve_right (by linarith only [hr2, sy, y0, y1])
      have x1 := hx1.resolve_right (by linarith only [hr2, sy, y0, y1])
      exact Or.inl ⟨eqVec x0 x1 (by linarith only [sx, x0, x1]),
        eqVec y0 y1 (by linarith only [sy, y0, y1])⟩
    · have s1 := hy1.resolve_left y1
      have r0 := hx0.resolve_left (by linarith only [sx, s1, hs2])
      have s2 := hy2.resolve_left (by linarith only [sy, y0, r0, hr1])
      have x0 : x 0 = 6/7 := by linarith only [sx, s1, s2]
      right
      rcases hx1 with x1 | r1
      · have r2 := hx2.resolve_left (by linarith only [sx, x0, x1])
        right
        exact ⟨eqVec x0 x1 (by linarith only [sx, x0, x1]),
          eqVec y0 (by linarith only [sy, y0, r0, r2]) (by linarith only [r0, r2])⟩
      · have x2 := hx2.resolve_right (by linarith only [sy, y0, r0, r1])
        left
        exact ⟨eqVec x0 (by linarith only [sx, x0, x2]) x2,
          eqVec y0 (by linarith only [r0, r1]) (by linarith only [sy, y0, r0, r1])⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    all_goals refine ⟨by norm_num [mixedVec], by norm_num [mixedVec], ?_, ?_⟩
    all_goals
      intro p hp
      norm_num [show ∀ a b c : ℝ, ![a, b, c] 2 = c from fun _ _ _ => rfl]
      linarith only [sum3 hp, hp.1 0, hp.1 1, hp.1 2]
