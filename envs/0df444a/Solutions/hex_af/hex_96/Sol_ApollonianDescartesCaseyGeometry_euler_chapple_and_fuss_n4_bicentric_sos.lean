-- Prove2me | solution 1 for ApollonianDescartesCaseyGeometry.euler_chapple_and_fuss_n4_bicentric_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:18:28.751097+00:00
-- url     : https://prove2.me/submissions/3546e1f6-71ad-4db2-a7d5-7c7e8d839422

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD
import Theorems.hex_a2.hex_db.Thm_ApollonianDescartesCaseyGeometry_sq_eq_zero_int
import Theorems.hex_12.hex_45.Thm_ApollonianDescartesCaseyGeometry_sq_nonneg_int

open ApollonianDescartesCaseyGeometry

theorem solution (R r d : Int) (hR : 0 < R) :
    (R ^ 2 - 2 * R * r = d ^ 2 → 2 * r ≤ R ∧ (2 * r = R ↔ d = 0)) ∧
    ((R ^ 2 - 2 * r ^ 2) * (R ^ 2 + d ^ 2) - d ^ 2 * (3 * R ^ 2 - d ^ 2)
      = (R ^ 2 - d ^ 2) ^ 2 - 2 * r ^ 2 * (R ^ 2 + d ^ 2)) ∧
    ((R ^ 2 - d ^ 2) ^ 2 = 2 * r ^ 2 * (R ^ 2 + d ^ 2) → 0 ≤ d → d ≤ R →
      2 * r ^ 2 ≤ R ^ 2 ∧ (2 * r ^ 2 = R ^ 2 ↔ d = 0)) := by
  have hR2 : 0 < R ^ 2 := by
    have hsq : R ^ 2 = R * R := by grind
    rw [hsq]; exact Int.mul_pos hR hR
  refine ⟨?_, by grind, ?_⟩
  · intro heul
    have hd2 := sq_nonneg_int d
    have hmul : R * (R - 2 * r) = d ^ 2 := by grind
    have hle : 2 * r ≤ R := by
      by_cases h : 2 * r ≤ R
      · exact h
      · have : R - 2 * r < 0 := by omega
        have : R * (R - 2 * r) < 0 := by
          have hp := Int.mul_pos hR (by omega : 0 < -(R - 2 * r))
          have hf : R * (-(R - 2 * r)) = -(R * (R - 2 * r)) := by grind
          omega
        omega
    refine ⟨hle, ?_⟩
    constructor
    · intro heq; rw [heq] at hmul; exact sq_eq_zero_int (by grind)
    · intro hd0; rw [hd0] at hmul
      rcases Int.mul_eq_zero.mp (by grind : R * (R - 2 * r) = 0) with h0 | h1
      · omega
      · omega
  · intro hfuss hd0 hdR
    have hdef : (R ^ 2 - 2 * r ^ 2) * (R ^ 2 + d ^ 2) = d ^ 2 * (3 * R ^ 2 - d ^ 2) := by grind
    have hd2_nn := sq_nonneg_int d
    have hden_pos : 0 < R ^ 2 + d ^ 2 := by omega
    have hd2_le_R2 : d ^ 2 ≤ R ^ 2 := by
      have hf : R ^ 2 - d ^ 2 = (R - d) * (R + d) := by grind
      have hp := Int.mul_nonneg (by omega : 0 ≤ R - d) (by omega : 0 ≤ R + d)
      omega
    have h3pos : 0 < 3 * R ^ 2 - d ^ 2 := by omega
    have hrhs_nn : 0 ≤ d ^ 2 * (3 * R ^ 2 - d ^ 2) := Int.mul_nonneg hd2_nn (by omega)
    have hle : 2 * r ^ 2 ≤ R ^ 2 := by
      by_cases h : 2 * r ^ 2 ≤ R ^ 2
      · exact h
      · have hp := Int.mul_pos (by omega : 0 < -(R ^ 2 - 2 * r ^ 2)) hden_pos
        have hf : -(R ^ 2 - 2 * r ^ 2) * (R ^ 2 + d ^ 2) = -((R ^ 2 - 2 * r ^ 2) * (R ^ 2 + d ^ 2)) := by grind
        omega
    refine ⟨hle, ?_⟩
    constructor
    · intro heq
      have hz : d ^ 2 * (3 * R ^ 2 - d ^ 2) = 0 := by rw [← hdef, heq]; grind
      rcases Int.mul_eq_zero.mp hz with h0 | h1
      · exact sq_eq_zero_int h0
      · omega
    · intro hd0'
      rw [hd0'] at hdef
      rcases Int.mul_eq_zero.mp (by grind : (R ^ 2 - 2 * r ^ 2) * (R ^ 2 + 0 ^ 2) = 0) with h0 | h1
      · omega
      · omega
