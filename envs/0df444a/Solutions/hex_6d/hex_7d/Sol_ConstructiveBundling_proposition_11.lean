-- Prove2me | solution 1 for ConstructiveBundling.proposition_11
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:58:57.525028+00:00
-- url     : https://prove2.me/submissions/d18037bf-2058-4fe9-8d91-ced57106a0dc

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model

open ConstructiveBundling

theorem solution (a b c d : ℝ) :
    (∃ x y : ℝ, y < x ∧ b < a * x ∧ d < c * x ∧ a * y < b ∧ c * y < d ∧ b * c ≤ a * d) ↔
      (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ b * c ≤ a * d) ∨
        (0 < a ∧ 0 < c ∧ b < 0 ∧ d < 0 ∧ b * c ≤ a * d) ∨
        (0 < a ∧ 0 < c ∧ b ≤ 0 ∧ 0 ≤ d) := by
  constructor
  · rintro ⟨x, y, hxy, hx, hx', hy, hy', h⟩
    have ha : 0 < a := by
      by_contra! hn
      exact (not_le.mpr (hy.trans hx)) (mul_le_mul_of_nonpos_left hxy.le hn)
    have hc : 0 < c := by
      by_contra! hn
      exact (not_le.mpr (hy'.trans hx')) (mul_le_mul_of_nonpos_left hxy.le hn)
    by_cases hb : 0 < b
    · exact Or.inl ⟨ha, hb, hc, pos_of_mul_pos_right ((mul_pos hb hc).trans_le h) ha.le, h⟩
    by_cases hd : d < 0
    · exact Or.inr (Or.inl ⟨ha, hc, neg_of_mul_neg_left (h.trans_lt (mul_neg_of_pos_of_neg ha hd)) hc.le, hd, h⟩)
    exact Or.inr (Or.inr ⟨ha, hc, le_of_not_gt hb, le_of_not_gt hd⟩)
  · intro h
    have h' : 0 < a ∧ 0 < c ∧ b * c ≤ a * d := by
      rcases h with ⟨ha, _, hc, _, hb⟩ | ⟨ha, hc, _, _, hb⟩ | ⟨ha, hc, hb, hd⟩
      · exact ⟨ha, hc, hb⟩
      · exact ⟨ha, hc, hb⟩
      · exact ⟨ha, hc, (mul_nonpos_of_nonpos_of_nonneg hb hc.le).trans (mul_nonneg ha.le hd)⟩
    obtain ⟨ha, hc, hb⟩ := h'
    have hbd : b / a ≤ d / c := (div_le_div_iff₀ ha hc).mpr (by rwa [mul_comm d])
    refine ⟨d / c + 1, b / a - 1, by linarith, ?_, ?_, ?_, ?_, hb⟩
    · rw [mul_comm, ← div_lt_iff₀ ha]; linarith
    · rw [mul_comm, ← div_lt_iff₀ hc]; linarith
    · rw [mul_comm, ← lt_div_iff₀ ha]; linarith
    · rw [mul_comm, ← lt_div_iff₀ hc]; linarith
