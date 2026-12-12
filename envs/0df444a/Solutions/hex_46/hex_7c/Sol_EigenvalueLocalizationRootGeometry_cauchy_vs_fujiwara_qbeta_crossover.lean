-- Prove2me | solution 1 for EigenvalueLocalizationRootGeometry.cauchy_vs_fujiwara_qbeta_crossover
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:08:21.293367+00:00
-- url     : https://prove2.me/submissions/7125ad2e-b6ac-4622-a448-4439ca9c4784

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW
import Theorems.hex_83.hex_da.Thm_EigenvalueLocalizationRootGeometry_pos_pow_int
import Theorems.hex_2a.hex_46.Thm_EigenvalueLocalizationRootGeometry_sq_nonneg_int

open EigenvalueLocalizationRootGeometry

theorem solution (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    (p < q → fujiwaraQBetaPow4Num p q < cauchyQBetaNum p q ^ 4) ∧
    (p = q → fujiwaraQBetaPow4Num p q = cauchyQBetaNum p q ^ 4) ∧
    (q < p → cauchyQBetaNum p q ^ 4 < fujiwaraQBetaPow4Num p q) := by
  have hq4 : 0 < q ^ 4 := pos_pow_int q hq 4
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have hple : p ≤ q := by omega
    have hc : cauchyQBetaNum p q ^ 4 = 16 * q ^ 4 := by
      simp only [cauchyQBetaNum, hple, ↓reduceIte]; grind
    have hp4_lt : p ^ 4 < q ^ 4 := by
      have hp2_nn : 0 ≤ p ^ 2 := sq_nonneg_int p
      have hq2_pos : 0 < q ^ 2 := pos_pow_int q hq 2
      have hq2_gt : p ^ 2 < q ^ 2 := by
        have hfac : q ^ 2 - p ^ 2 = (q - p) * (q + p) := by grind
        have hpos : 0 < (q - p) * (q + p) := Int.mul_pos (by omega) (by omega)
        omega
      have hfac2 : q ^ 4 - p ^ 4 = (q ^ 2 - p ^ 2) * (q ^ 2 + p ^ 2) := by grind
      have hpos2 : 0 < (q ^ 2 - p ^ 2) * (q ^ 2 + p ^ 2) := Int.mul_pos (by omega) (by omega)
      omega
    simp only [fujiwaraQBetaPow4Num]
    split <;> omega
  · intro heq
    subst heq
    have hle : p ≤ p := Int.le_refl p
    have hnot : ¬(16 * p ^ 4 ≤ 8 * p ^ 4) := by omega
    simp only [cauchyQBetaNum, fujiwaraQBetaPow4Num, hle, hnot, ↓reduceIte]
    grind
  · intro hgt
    have hnot_le : ¬(p ≤ q) := by omega
    have hc : cauchyQBetaNum p q = q + p := by
      simp only [cauchyQBetaNum, hnot_le, ↓reduceIte]
    have hp_pos : 0 < p := by omega
    have hp2 : 0 < p ^ 2 := pos_pow_int p hp_pos 2
    have hp3 : 0 < p ^ 3 := pos_pow_int p hp_pos 3
    have hq2 : 0 < q ^ 2 := pos_pow_int q hq 2
    have hq3 : 0 < q ^ 3 := pos_pow_int q hq 3
    have hfac : 16 * p ^ 4 - (q + p) ^ 4
        = (p - q) * (15 * p ^ 3 + 11 * p ^ 2 * q + 5 * p * q ^ 2 + q ^ 3) := by grind
    have hpoly_pos : 0 < 15 * p ^ 3 + 11 * p ^ 2 * q + 5 * p * q ^ 2 + q ^ 3 := by
      have ht1 : 0 < p ^ 2 * q := Int.mul_pos hp2 hq
      have ht2 : 0 < p * q ^ 2 := Int.mul_pos hp_pos hq2
      have ha1 : 11 * p ^ 2 * q = 11 * (p ^ 2 * q) := by grind
      have ha2 : 5 * p * q ^ 2 = 5 * (p * q ^ 2) := by grind
      omega
    have hdiff_pos : 0 < 16 * p ^ 4 - (q + p) ^ 4 := by
      rw [hfac]; exact Int.mul_pos (by omega) hpoly_pos
    have hnot_f : ¬(16 * p ^ 4 ≤ 8 * q ^ 4) := by
      have hp4_gt : q ^ 4 < p ^ 4 := by
        have hq2_lt : q ^ 2 < p ^ 2 := by
          have hf : p ^ 2 - q ^ 2 = (p - q) * (p + q) := by grind
          have hpos : 0 < (p - q) * (p + q) := Int.mul_pos (by omega) (by omega)
          omega
        have hf2 : p ^ 4 - q ^ 4 = (p ^ 2 - q ^ 2) * (p ^ 2 + q ^ 2) := by grind
        have hpos2 : 0 < (p ^ 2 - q ^ 2) * (p ^ 2 + q ^ 2) := Int.mul_pos (by omega) (by omega)
        omega
      omega
    simp only [fujiwaraQBetaPow4Num, hnot_f, ↓reduceIte, hc]
    omega
