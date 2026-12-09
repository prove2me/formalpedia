-- Prove2me | solution 1 for LaplacianSnnQuantum.thm3_n0_ge2_bottleneck_and_n8_contradiction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:30:37.508655+00:00
-- url     : https://prove2.me/submissions/573f6d5c-9339-4e01-804c-c7cbff63ac1e

import Definitions.hex_e7.hex_13.Def_LaplacianSnnQuantumCore_84C8Y9

open LaplacianSnnQuantum LaplacianSnnQuantum.ZEis

theorem solution (n0 m : Int)
    (_hn0 : n0 ≥ 2) (hm : m ≥ 3)
    (hcap : 2 + 2 * (m - 1) * n0 + m * (m - 1) ≤ 2 * (m * (m - 1))) :
    (m ≥ 2 * n0 + 1 ∧ n0 + m ≥ 3 * n0 + 1) ∧ (6 * 110 < 26 * 26) := by
  have h1 : 2 + 2 * (m - 1) * n0 ≤ m * (m - 1) := by omega
  have h2 : (m - 1) * (m - 2 * n0) ≥ 2 := by
    have hexp : m * (m - 1) - 2 * (m - 1) * n0 = (m - 1) * (m - 2 * n0) := by
      have c1 : m * (m - 1) = (m - 1) * m := Int.mul_comm m (m - 1)
      have c2 : 2 * (m - 1) * n0 = (m - 1) * (2 * n0) := by
        rw [Int.mul_assoc, Int.mul_comm 2 ((m - 1) * n0), Int.mul_assoc, Int.mul_comm n0 2]
      rw [c1, c2, ← Int.mul_sub]
    omega
  have hm_ge : m ≥ 2 * n0 + 1 := by
    have hsplit : m ≤ 2 * n0 ∨ 2 * n0 + 1 ≤ m := by omega
    rcases hsplit with hle | hgt
    · have ha : 0 ≤ m - 1 := by omega
      have hb : 0 ≤ -(m - 2 * n0) := by omega
      have hp := Int.mul_nonneg ha hb
      rw [Int.mul_neg] at hp
      omega
    · omega
  exact ⟨⟨hm_ge, by omega⟩, by decide⟩
