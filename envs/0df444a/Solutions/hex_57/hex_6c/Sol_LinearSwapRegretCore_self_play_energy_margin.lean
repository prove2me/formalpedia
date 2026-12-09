-- Prove2me | solution 1 for LinearSwapRegretCore.self_play_energy_margin
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:54:45.647552+00:00
-- url     : https://prove2.me/submissions/1cb73ed7-741d-42a5-9f64-03e377daf43a

import Definitions.hex_71.hex_53.Def_LinearSwapRegretCore_9FGTXD
import Theorems.hex_ad.hex_fe.Thm_LinearSwapRegretCore_sq_nonneg

open LinearSwapRegretCore

theorem solution (n M C : Int) (hC : C ≤ 200 * (M * M * (M * M))) :
    let gamma := 320 * n * (M * M)
    gamma * gamma = 4 * (128 * (n * n) * (200 * (M * M * (M * M)))) ∧
    4 * (128 * (n * n) * C) ≤ gamma * gamma := by
  dsimp only
  have hM2 : (M * M) * (M * M) = M * M * (M * M) := rfl
  have hg : (320 * n * (M * M)) * (320 * n * (M * M)) =
      102400 * ((n * n) * (M * M * (M * M))) := by
    have sq3 : ∀ p q r : Int, (p * q * r) * (p * q * r) = (p * p) * ((q * q) * (r * r)) := by
      intro p q r
      have sq2 : ∀ u v : Int, (u * v) * (u * v) = (u * u) * (v * v) := by
        intro u v
        calc (u * v) * (u * v) = u * (v * (u * v)) := Int.mul_assoc _ _ _
          _ = u * (u * (v * v)) := by rw [← Int.mul_assoc v u v, Int.mul_comm v u, Int.mul_assoc]
          _ = (u * u) * (v * v) := (Int.mul_assoc _ _ _).symm
      rw [sq2 (p * q) r, sq2 p q, Int.mul_assoc]
    rw [sq3 320 n (M * M)]
    rfl
  have hr : 4 * (128 * (n * n) * (200 * (M * M * (M * M)))) =
      102400 * ((n * n) * (M * M * (M * M))) := by
    calc 4 * (128 * (n * n) * (200 * (M * M * (M * M))))
        = 4 * ((128 * (n * n) * 200) * (M * M * (M * M))) := by rw [Int.mul_assoc (128 * (n * n))]
      _ = 4 * ((128 * 200 * (n * n)) * (M * M * (M * M))) := by
            rw [Int.mul_assoc 128 (n * n) 200, Int.mul_comm (n * n) 200, ← Int.mul_assoc 128 200 (n * n)]
      _ = (4 * (128 * 200)) * ((n * n) * (M * M * (M * M))) := by rw [Int.mul_assoc (128 * 200), ← Int.mul_assoc]
      _ = 102400 * ((n * n) * (M * M * (M * M))) := rfl
  refine ⟨by rw [hg, hr], ?_⟩
  rw [hg, ← hr]
  have hnn : 0 ≤ 4 * (128 * (n * n)) := Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (sq_nonneg n))
  have hd : 0 ≤ (4 * (128 * (n * n))) * (200 * (M * M * (M * M)) - C) := Int.mul_nonneg hnn (by omega)
  rw [Int.mul_sub, Int.mul_assoc 4, Int.mul_assoc 4] at hd
  omega
