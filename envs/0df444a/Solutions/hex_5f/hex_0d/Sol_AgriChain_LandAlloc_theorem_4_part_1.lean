-- Prove2me | solution 1 for AgriChain.LandAlloc.theorem_4_part_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:12:51.873121+00:00
-- url     : https://prove2.me/submissions/bfd76a4e-caca-49c6-9bdc-f457795b4b2e

import Mathlib
import Definitions.hex_cb.hex_f9.Def_AgriChain_LandAlloc_Model

open AgriChain
open AgriChain.LandAlloc

theorem solution (C : Chain) (hC : C.Standing)
    (hmargin : (C.pe - C.c2 - C.po) / C.K2 ≤ (C.pe - C.c1 - C.po) / C.K1) :
    ∀ y1 y2 : ℝ, 0 ≤ y1 → 0 ≤ y2 → wtp2 C y1 y2 ≤ wtp1 C y1 y2 := by
      intro y1 y2 hy1 hy2
      obtain ⟨hc, hK1, hK2, hpo, hpob⟩ := hC
      have hm : (C.pe - C.c2 - C.po) * C.K1 ≤ (C.pe - C.c1 - C.po) * C.K2 := by
        rw [div_le_div_iff₀ hK2 hK1] at hmargin; linarith
      have hY : 0 ≤ y1 + y2 := by linarith
      have hsub : wtpSet2 C y1 y2 ⊆ wtpSet1 C y1 y2 := by
        intro p hp
        obtain ⟨hp1, hp2, hp3⟩ := hp
        refine ⟨hp1, by linarith, ?_⟩
        intro p2 hp2'
        simp only [g1, if_pos hp1, if_neg (not_le.mpr hp2')]
        rcases eq_or_lt_of_le hp1 with h | h
        · subst h
          have : min C.K1 (max (y1 + y2 - C.K2) 0) ≤ min C.K1 (y1 + y2) :=
            min_le_min (le_refl _) (max_le (by linarith) hY)
          have : 0 ≤ C.pe - C.c1 - C.po := by linarith
          nlinarith
        · have h3 := hp3 C.po (le_refl _)
          simp only [g2, if_neg (not_le.mpr h), if_pos (le_refl C.po)] at h3
          have hq : 0 < p - C.po := by linarith
          rcases le_total (y1 + y2) C.K1 with h1 | h1 <;>
          rcases le_total (y1 + y2) C.K2 with h2 | h2
          · rw [max_eq_right (by linarith : y1 + y2 - C.K2 ≤ 0), min_eq_right hK1.le, min_eq_right h1]
            nlinarith
          · rw [max_eq_left (by linarith : 0 ≤ y1 + y2 - C.K2), min_eq_right (by linarith : y1 + y2 - C.K2 ≤ C.K1), min_eq_right h1]
            rw [max_eq_right (by linarith : y1 + y2 - C.K1 ≤ 0), min_eq_right hK2.le, min_eq_left h2] at h3
            nlinarith
          · rw [max_eq_right (by linarith : y1 + y2 - C.K2 ≤ 0), min_eq_right hK1.le, min_eq_left h1]
            nlinarith
          · rw [max_eq_left (by linarith : 0 ≤ y1 + y2 - C.K2), min_eq_left h1]
            rw [max_eq_left (by linarith : 0 ≤ y1 + y2 - C.K1), min_eq_left h2] at h3
            rcases le_total C.K1 (y1 + y2 - C.K2) with h4 | h4
            · rw [min_eq_left (by linarith : C.K2 ≤ y1 + y2 - C.K1)] at h3
              nlinarith
            · rw [min_eq_right h4]
              rw [min_eq_right (by linarith : y1 + y2 - C.K1 ≤ C.K2)] at h3
              have e : (C.pe - C.c2 - C.po) * (C.K1 + C.K2 - (y1 + y2)) ≥ (p - C.po) * C.K2 := by nlinarith
              have f : 0 ≤ C.K1 + C.K2 - (y1 + y2) := by linarith
              nlinarith [mul_le_mul_of_nonneg_right hm f, mul_le_mul_of_nonneg_left e hK1.le]
      have hne : (wtpSet2 C y1 y2).Nonempty := by
        refine ⟨C.po, le_refl _, hpob, ?_⟩
        intro p1 hp1
        simp only [g2, if_pos (le_refl C.po), if_pos hp1]
        simp
      have hbdd : BddAbove (wtpSet1 C y1 y2) := ⟨C.pe - C.c1, fun p hp => hp.2.1⟩
      exact csSup_le_csSup hbdd hne hsub
