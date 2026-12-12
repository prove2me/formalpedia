-- Prove2me | solution 1 for CliffordSchurWeyl.thm30_all_n_diagonal_nogo_mu22
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:34:49.362149+00:00
-- url     : https://prove2.me/submissions/7dae5020-2b76-41d7-9803-7cd33e852bd4

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD
import Theorems.hex_b2.hex_f8.Thm_CliffordSchurWeyl_mul_cp
import Theorems.hex_86.hex_f4.Thm_CliffordSchurWeyl_mul_sub_sq
import Theorems.hex_56.hex_67.Thm_CliffordSchurWeyl_sq_nonneg

open CliffordSchurWeyl

theorem solution (d Ke K3 : Int) (hd : 4 ≤ d)
    (hKe : 2 * d - 1 ≤ Ke) (hK3 : K3 ≤ 1) :
    2 * (d - 1) * (d * d - 2 * d - 2) ≤ d * d * (Ke - K3) - 4 * (d * d - 1) ∧
    0 < 2 * (d - 1) * (d * d - 2 * d - 2) := by
  have h1 : 2 * d - 2 ≤ Ke - K3 := by omega
  have hdd := sq_nonneg d
  have hmul : d * d * (2 * d - 2) ≤ d * d * (Ke - K3) := Int.mul_le_mul_of_nonneg_left h1 hdd
  have hid : d * d * (2 * d - 2) - 4 * (d * d - 1) = 2 * (d - 1) * (d * d - 2 * d - 2) := by
    simp only [Int.mul_sub, Int.sub_mul]
    have c1 : d * d * (2 * d) = 2 * (d * d * d) := by ac_rfl
    have c2 : 2 * d * (d * d) = 2 * (d * d * d) := by ac_rfl
    have c3 : 2 * d * (2 * d) = 4 * (d * d) := by rw [mul_cp]; rfl
    rw [c1, c2, c3]; omega
  have hpos_q : 0 < d * d - 2 * d - 2 := by
    have hsq := sq_nonneg (d - 4)
    have hrew : d * d - 2 * d - 2 = (d - 4) * (d - 4) + 6 * (d - 4) + 6 := by
      rw [mul_sub_sq d 4]; omega
    omega
  have hpos : 0 < 2 * (d - 1) * (d * d - 2 * d - 2) :=
    Int.mul_pos (by omega) hpos_q
  exact ⟨by omega, hpos⟩
