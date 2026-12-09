-- Prove2me | solution 2 for Airr_9TJVTH.ym222_riccati_casimir_matching
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:00:42.38429+00:00
-- url     : https://prove2.me/submissions/6b987e05-086a-45a0-b554-562a54ef86d7

import Definitions.hex_62.hex_e6.Def_Core_9TJVTH
import Theorems.hex_8e.hex_25.Thm_Airr_9TJVTH_add_comm_z
import Theorems.hex_b5.hex_f9.Thm_Airr_9TJVTH_add_mul_z
import Theorems.hex_86.hex_b1.Thm_Airr_9TJVTH_eq_add_of_le_z
import Theorems.hex_27.hex_28.Thm_Airr_9TJVTH_le_add_left_z

open Airr_9TJVTH

theorem solution (k : Nat) :
    let N := k + 2
    2 * (N * N - 2) + 2 = 2 * (N * N - 1) ∧ 4 ≤ N * N := by
  have hge4 : 4 ≤ (k + 2) * (k + 2) := by
    have hsq : (k + 2) * (k + 2) = k * k + (2 * k + 2 * k) + 4 := by
      calc
        (k + 2) * (k + 2) = (k + 2) * k + (k + 2) * 2 := Nat.mul_add _ _ _
        _ = (k * k + 2 * k) + (k * 2 + 4) := by rw [add_mul_z, add_mul_z]
        _ = (k * k + 2 * k) + (2 * k + 4) := by rw [Nat.mul_comm k 2]
        _ = k * k + (2 * k + (2 * k + 4)) := Nat.add_assoc _ _ _
        _ = k * k + ((2 * k + 2 * k) + 4) := congrArg (k * k + ·) (Nat.add_assoc _ _ _).symm
        _ = k * k + (2 * k + 2 * k) + 4 := (Nat.add_assoc _ _ _).symm
    rw [hsq]
    exact le_add_left_z 4 (k * k + (2 * k + 2 * k))
  rcases eq_add_of_le_z hge4 with ⟨m, hm⟩
  have h1 : (k + 2) * (k + 2) - 2 = m + 2 := by
    rw [hm, add_comm_z 4 m]
    rfl
  have h2 : (k + 2) * (k + 2) - 1 = m + 3 := by
    rw [hm, add_comm_z 4 m]
    rfl
  refine ⟨?_, hge4⟩
  rw [h1, h2]
  rfl
