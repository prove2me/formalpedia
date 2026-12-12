-- Prove2me | solution 2 for YM247.d4_orbit_grid_and_antipodal_parity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:23:30.674357+00:00
-- url     : https://prove2.me/submissions/8a766bd8-f6cc-4a7c-b5b1-e9b361618f38

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem solution (m j : Nat) :
    let L := 2 * m
    let V := 8 * L^4
    let E := 12 * V
    let P := 32 * V
    32 * ((2 * L)^3 * L) = P ∧
    8 * E = 3 * P ∧
    (2 * j + 1 + L) % 2 = 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have hpow : (2 * (2 * m))^3 * (2 * m) = 8 * (2 * m)^4 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      have h1 : 2 * (2 * m) = 4 * m := by omega
      rw [h1]
      have a1 : (4 * m) * (4 * m) = 16 * (m * m) := by
        rw [Nat.mul_assoc 4 m (4 * m), ← Nat.mul_assoc m 4 m, Nat.mul_comm m 4,
            Nat.mul_assoc 4 m m, ← Nat.mul_assoc 4 4 (m * m)]
      have a2 : (2 * m) * (2 * m) = 4 * (m * m) := by
        rw [Nat.mul_assoc 2 m (2 * m), ← Nat.mul_assoc m 2 m, Nat.mul_comm m 2,
            Nat.mul_assoc 2 m m, ← Nat.mul_assoc 2 2 (m * m)]
      have a3 : (4 * m) * (4 * m) * (4 * m) * (2 * m) = (16 * (m * m)) * ((4 * m) * (2 * m)) := by
        rw [a1, Nat.mul_assoc]
      have a4 : (4 * m) * (2 * m) = 8 * (m * m) := by
        rw [Nat.mul_assoc 4 m (2 * m), ← Nat.mul_assoc m 2 m, Nat.mul_comm m 2,
            Nat.mul_assoc 2 m m, ← Nat.mul_assoc 4 2 (m * m)]
      have b1 : (2 * m) * (2 * m) * (2 * m) * (2 * m) = (4 * (m * m)) * (4 * (m * m)) := by
        rw [Nat.mul_assoc ((2 * m) * (2 * m)), a2]
      have c1 : (16 * (m * m)) * (8 * (m * m)) = 128 * ((m * m) * (m * m)) := by
        rw [Nat.mul_assoc 16 (m * m) (8 * (m * m)), ← Nat.mul_assoc (m * m) 8 (m * m),
            Nat.mul_comm (m * m) 8, Nat.mul_assoc 8 (m * m) (m * m), ← Nat.mul_assoc 16 8]
      have c2 : 8 * ((4 * (m * m)) * (4 * (m * m))) = 128 * ((m * m) * (m * m)) := by
        have d1 : (4 * (m * m)) * (4 * (m * m)) = 16 * ((m * m) * (m * m)) := by
          rw [Nat.mul_assoc 4 (m * m) (4 * (m * m)), ← Nat.mul_assoc (m * m) 4 (m * m),
              Nat.mul_comm (m * m) 4, Nat.mul_assoc 4 (m * m) (m * m), ← Nat.mul_assoc 4 4]
        rw [d1, ← Nat.mul_assoc 8 16]
      rw [a3, a4, b1, c1, c2]
    rw [hpow]
  · omega
  · omega
