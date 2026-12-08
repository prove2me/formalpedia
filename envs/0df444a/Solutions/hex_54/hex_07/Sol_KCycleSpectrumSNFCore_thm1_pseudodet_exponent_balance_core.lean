-- Prove2me | solution 1 for KCycleSpectrumSNFCore.thm1_pseudodet_exponent_balance_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T16:50:17.613325+00:00
-- url     : https://prove2.me/submissions/cf44ff23-c073-4d5d-86dd-cc64583e69aa

import Definitions.hex_d5.hex_33.Def_KCycleSpectrumSNFCore_82Y85R

open KCycleSpectrumSNFCore

theorem solution (n k D : Nat)
    (hbound : 2 * D * k ≤ n + 2 * k - 1) (hn : n ≥ 1) :
    (layerSum n k D + k * D * (D - 1) = D * (n - 1)) ∧
    (D ∣ layerSum n k D) ∧
    (k * (D - 1) ≤ n → D * n - D * (D - 1) * k = D * (n - k * (D - 1))) ∧
    (∀ gA gB gk gAB : Nat, gk ≤ gA → gAB ≥ 1 → gAB ≤ gB →
      gA + gB + gAB = (gA - gk) + (gB - 1) + gk + 1 + gAB) := by
  have hsum : layerSum n k D + k * D * (D - 1) = D * (n - 1) := by
    induction D with
    | zero => simp [layerSum]
    | succ d ih =>
      have hb_prev : 2 * d * k ≤ n + 2 * k - 1 := by
        have hstep : 2 * d * k ≤ 2 * (d + 1) * k :=
          Nat.mul_le_mul_right k (by omega)
        exact Nat.le_trans hstep hbound
      have ih' := ih hb_prev
      simp only [layerSum]
      have hterm : 2 * d * k ≤ n - 1 := by
        have h2d : 2 * (d + 1) * k = 2 * d * k + 2 * k := by
          calc 2 * (d + 1) * k = (2 * d + 2) * k := by
                have : 2 * (d + 1) = 2 * d + 2 := by omega
                rw [this]
            _ = 2 * d * k + 2 * k := Nat.add_mul (2 * d) 2 k
        omega
      have hdiff : k * (d + 1) * d = k * d * (d - 1) + 2 * d * k := by
        cases d with
        | zero => simp
        | succ m =>
          have h1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
          rw [h1]
          have hL : k * (m + 1 + 1) * (m + 1) = k * (m + 1) * (m + 1) + k * (m + 1) := by
            have hk1 : k * (m + 1 + 1) = k * (m + 1) + k := by
              rw [Nat.mul_add k (m + 1) 1, Nat.mul_one]
            rw [hk1, Nat.add_mul]
          have hR : k * (m + 1) * (m + 1) = k * (m + 1) * m + k * (m + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
          have h2 : 2 * (m + 1) * k = k * (m + 1) + k * (m + 1) := by
            calc 2 * (m + 1) * k = ((m + 1) + (m + 1)) * k := by
                  have : 2 * (m + 1) = (m + 1) + (m + 1) := by omega
                  rw [this]
              _ = (m + 1) * k + (m + 1) * k := Nat.add_mul _ _ _
              _ = k * (m + 1) + k * (m + 1) := by rw [Nat.mul_comm (m + 1) k]
          rw [hL, hR, h2]
          omega
      have hsub_d : d + 1 - 1 = d := Nat.add_sub_cancel d 1
      rw [hsub_d, hdiff]
      have hRHS : (d + 1) * (n - 1) = d * (n - 1) + (n - 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hRHS]
      omega
  refine ⟨hsum, ?_, ?_, ?_⟩
  · have hls : layerSum n k D = D * (n - 1) - k * D * (D - 1) := by omega
    rw [hls]
    have hd1 : D ∣ D * (n - 1) := Nat.dvd_mul_right D (n - 1)
    have hcomm : k * D * (D - 1) = D * (k * (D - 1)) := by
      calc k * D * (D - 1) = (D * k) * (D - 1) := by rw [Nat.mul_comm k D]
        _ = D * (k * (D - 1)) := Nat.mul_assoc D k (D - 1)
    have hd2 : D ∣ k * D * (D - 1) := by
      rw [hcomm]
      exact Nat.dvd_mul_right D (k * (D - 1))
    exact Nat.dvd_sub hd1 hd2
  · intro _
    have hcomm : D * (D - 1) * k = D * (k * (D - 1)) := by
      calc D * (D - 1) * k = D * ((D - 1) * k) := Nat.mul_assoc D (D - 1) k
        _ = D * (k * (D - 1)) := by rw [Nat.mul_comm (D - 1) k]
    rw [hcomm, ← Nat.mul_sub_left_distrib]
  · intro gA gB gk gAB h1 h2 h3
    omega
