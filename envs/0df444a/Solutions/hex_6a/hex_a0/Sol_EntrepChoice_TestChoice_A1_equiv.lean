-- Prove2me | solution 1 for EntrepChoice.TestChoice.A1_equiv
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:33:01.913901+00:00
-- url     : https://prove2.me/submissions/51ec6a6b-7159-400e-bf06-79d2768ad19e

import Mathlib
import Definitions.hex_fb.hex_d5.Def_EntrepChoice_TestChoice_Setting

open EntrepChoice.TestChoice

private lemma scaled_difference_iff {a b c d k : ℝ} (hk : 0 < k)
    (h : b - a = k * (d - c)) : a ≤ b ↔ c ≤ d := by
  rw [← sub_nonneg, h, mul_nonneg_iff_of_pos_left hk, sub_nonneg]

theorem solution (P : Params) (hP : Standing P) (T : Test)
    (hlv : 0 < T.lv ∧ T.lv < 1) (hls : 0 < T.ls ∧ T.ls < 1) :
    (A1 P T ↔ (P.p0 ≤ p1 P T .HB ∧ p1 P T .LG ≤ P.p0 ∧
                e1 P T .HB ≤ P.e0 ∧ P.e0 ≤ e1 P T .LG)) ∧
    (P.p0 ≤ p1 P T .HB ↔ P.e0 / (1 - P.e0) ≤ T.lv / (1 - T.ls)) ∧
    (p1 P T .LG ≤ P.p0 ↔ (1 - T.lv) / T.ls ≤ P.e0 / (1 - P.e0)) ∧
    (e1 P T .HB ≤ P.e0 ↔ (1 - T.ls) / T.lv ≤ P.p0 / (1 - P.p0)) ∧
    (P.e0 ≤ e1 P T .LG ↔ P.p0 / (1 - P.p0) ≤ T.ls / (1 - T.lv)) := by
  have hp := sub_pos.mpr hP.p0_lt_one
  have he := sub_pos.mpr hP.e0_lt_one
  have hv := sub_pos.mpr hlv.2
  have hs := sub_pos.mpr hls.2
  have hHB : 0 < sigMass P T .HB := by
    simp only [sigMass, sumStates, joint, prior, sigProb, mul_zero, zero_add, add_zero]
    exact add_pos (mul_pos (mul_pos hP.p0_pos he) hlv.1) (mul_pos (mul_pos hp hP.e0_pos) hs)
  have hLG : 0 < sigMass P T .LG := by
    simp only [sigMass, sumStates, joint, prior, sigProb, mul_zero, zero_add, add_zero]
    exact add_pos (mul_pos (mul_pos hP.p0_pos he) hv) (mul_pos (mul_pos hp hP.e0_pos) hls.1)
  simp only [p1, e1, le_div_iff₀ hHB, div_le_iff₀ hLG, div_le_iff₀ hHB, le_div_iff₀ hLG,
    div_le_div_iff₀ he hs, div_le_div_iff₀ hls.1 he, div_le_div_iff₀ hlv.1 hp,
    div_le_div_iff₀ hp hv]
  refine ⟨⟨fun h => ⟨h.hb_idea, h.lg_idea, h.hb_strat, h.lg_strat⟩,
    fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [sigMass, sumStates, ideaMass, stratMass, joint, prior, sigProb, mul_zero,
      zero_add, add_zero]
  · apply scaled_difference_iff (mul_pos hP.p0_pos hp)
    ring
  · apply scaled_difference_iff (mul_pos hP.p0_pos hp)
    ring
  · apply scaled_difference_iff (mul_pos hP.e0_pos he)
    ring
  · apply scaled_difference_iff (mul_pos hP.e0_pos he)
    ring
