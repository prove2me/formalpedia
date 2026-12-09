-- Prove2me | solution 1 for TwoAdicNegacyclicSubPyramidCore.thm1_odd_terminal_apex_and_diagonal_arithmetic
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:57:27.512593+00:00
-- url     : https://prove2.me/submissions/dac66c15-7e5f-444c-a5b3-ab2efbe0368d

import Definitions.hex_ae.hex_4c.Def_TwoAdicNegacyclicSubPyramidCore_8D4T6V

open TwoAdicNegacyclicSubPyramidCore

theorem solution (r t : Nat) :
    let k := 2 * r + 3
    let h := 2 * r + 2
    let Lk := 2 * k * h
    let N0 := t * Lk + Lk - h
    (∀ w : Nat, w < h →
      N0 + w = (2 * t * h + 2 * h - 1) * k + (w + 1) ∧
      N0 + w = (2 * t * k + 2 * k - 1) * h + w ∧
      (2 * t * k + 2 * k - 1) % 2 = 1) ∧
    (N0 - 1 = (2 * t * h + 2 * h - 1) * k ∧
     N0 - 1 = (2 * t * k + 2 * k - 2) * h + (h - 1) ∧
     (2 * t * k + 2 * k - 2) % 2 = 0) ∧
    (∀ w : Nat, 2 ≤ w → w ≤ h →
      N0 - w = (2 * t * h + 2 * h - 2) * k + (k + 1 - w) ∧
      N0 - w = (2 * t * k + 2 * k - 2) * h + (h - w)) := by
  intro k h Lk N0
  have hLk_ge : h ≤ Lk := by
    have h2 : 1 * h ≤ (2 * k) * h := Nat.mul_le_mul_right h (by omega)
    simpa [Lk] using h2
  have h2th_pos : 1 ≤ 2 * t * h + 2 * h := by omega
  have h2tk_factor : 2 * t * k + 2 * k = 2 * (t * k + k) := by
    rw [Nat.mul_assoc, ← Nat.mul_add]
  have h2tk_pos : 1 ≤ t * k + k := by
    have hk_pos : 1 ≤ k := by omega
    omega
  have hpar_odd : (2 * t * k + 2 * k - 1) % 2 = 1 := by
    rw [h2tk_factor]
    omega
  have hpar_even : (2 * t * k + 2 * k - 2) % 2 = 0 := by
    rw [h2tk_factor]
    omega
  have hN0_eq1 : N0 = (2 * t * h + 2 * h - 1) * k + 1 := by
    have hmul : (t + 1) * Lk = (2 * t * h + 2 * h) * k := by
      dsimp only [Lk]
      calc
        (t + 1) * (2 * k * h) = t * (2 * k * h) + 2 * k * h := by rw [Nat.add_mul, Nat.one_mul]
        _ = (2 * t * h) * k + (2 * h) * k := by
          have ha : t * (2 * k * h) = (2 * t * h) * k := by
            calc
              t * (2 * k * h) = (t * 2) * (k * h) := by
                rw [Nat.mul_assoc 2 k h, ← Nat.mul_assoc t 2 (k * h)]
              _ = (2 * t) * (h * k) := by rw [Nat.mul_comm t 2, Nat.mul_comm k h]
              _ = (2 * t * h) * k := by rw [← Nat.mul_assoc]
          have hb : 2 * k * h = (2 * h) * k := by
            rw [Nat.mul_assoc, Nat.mul_comm k h, ← Nat.mul_assoc]
          rw [ha, hb]
        _ = (2 * t * h + 2 * h) * k := by rw [← Nat.add_mul]
    have hN0_raw : N0 + h = (t + 1) * Lk := by
      dsimp only [N0]
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hsub : (2 * t * h + 2 * h - 1) * k + k = (2 * t * h + 2 * h) * k := by
      calc
        (2 * t * h + 2 * h - 1) * k + k = (2 * t * h + 2 * h - 1 + 1) * k := by
          rw [Nat.add_mul, Nat.one_mul]
        _ = (2 * t * h + 2 * h) * k := by rw [Nat.sub_add_cancel h2th_pos]
    omega
  have hN0_eq2 : N0 = (2 * t * k + 2 * k - 1) * h := by
    have hmul : (t + 1) * Lk = (2 * t * k + 2 * k) * h := by
      dsimp only [Lk]
      calc
        (t + 1) * (2 * k * h) = t * (2 * k * h) + 2 * k * h := by rw [Nat.add_mul, Nat.one_mul]
        _ = (2 * t * k) * h + (2 * k) * h := by
          have ha : t * (2 * k * h) = (2 * t * k) * h := by
            rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm t 2]
          rw [ha]
        _ = (2 * t * k + 2 * k) * h := by rw [← Nat.add_mul]
    have hN0_raw : N0 + h = (t + 1) * Lk := by
      dsimp only [N0]
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hsub : (2 * t * k + 2 * k - 1) * h + h = (2 * t * k + 2 * k) * h := by
      have hpos : 1 ≤ 2 * t * k + 2 * k := by rw [h2tk_factor]; omega
      calc
        (2 * t * k + 2 * k - 1) * h + h = (2 * t * k + 2 * k - 1 + 1) * h := by
          rw [Nat.add_mul, Nat.one_mul]
        _ = (2 * t * k + 2 * k) * h := by rw [Nat.sub_add_cancel hpos]
    omega
  have hN0_eq2_prev : N0 = (2 * t * k + 2 * k - 2) * h + h := by
    have hsub : (2 * t * k + 2 * k - 2) + 1 = 2 * t * k + 2 * k - 1 := by
      rw [h2tk_factor]; omega
    calc
      N0 = (2 * t * k + 2 * k - 1) * h := hN0_eq2
      _ = ((2 * t * k + 2 * k - 2) + 1) * h := by rw [hsub]
      _ = (2 * t * k + 2 * k - 2) * h + h := by rw [Nat.add_mul, Nat.one_mul]
  have hN0_eq1_prev : N0 = (2 * t * h + 2 * h - 2) * k + (k + 1) := by
    have hsub : (2 * t * h + 2 * h - 2) + 1 = 2 * t * h + 2 * h - 1 := by omega
    calc
      N0 = (2 * t * h + 2 * h - 1) * k + 1 := hN0_eq1
      _ = ((2 * t * h + 2 * h - 2) + 1) * k + 1 := by rw [hsub]
      _ = (2 * t * h + 2 * h - 2) * k + k + 1 := by rw [Nat.add_mul, Nat.one_mul]
      _ = (2 * t * h + 2 * h - 2) * k + (k + 1) := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro w _
    exact ⟨by omega, by omega, hpar_odd⟩
  · exact ⟨by omega, by omega, hpar_even⟩
  · intro w hw2 hwh
    exact ⟨by omega, by omega⟩
