-- Prove2me | solution 1 for OV82.composite_mod3_3weight_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:43:04.287384+00:00
-- url     : https://prove2.me/submissions/b68c4327-1cc2-4466-86d0-4c1cf94160c3

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM
import Theorems.hex_a9.hex_1a.Thm_OV82_binom_adj_ratio
import Theorems.hex_32.hex_11.Thm_OV82_binom_symm

open OV82

theorem solution (m : Nat) (hm : m ≥ 1) :
    binom (3 * m - 1) (m - 1) + binom (3 * m - 1) (2 * m) = binom (3 * m - 1) m := by
  have hsym : binom (3 * m - 1) (2 * m) = binom (3 * m - 1) (m - 1) := by
    have h1 : 3 * m - 1 - (m - 1) = 2 * m := by omega
    rw [← h1]
    exact binom_symm (3 * m - 1) (m - 1) (by omega)
  rw [hsym]
  have hrat := binom_adj_ratio (3 * m - 1) (m - 1) (by omega)
  have h1 : m - 1 + 1 = m := by omega
  have h2 : 3 * m - 1 - (m - 1) = 2 * m := by omega
  rw [h1, h2] at hrat
  have h3 : m * binom (3 * m - 1) m = m * (binom (3 * m - 1) (m - 1) + binom (3 * m - 1) (m - 1)) := by
    rw [hrat, Nat.mul_add]
    have : 2 * m * binom (3 * m - 1) (m - 1) =
        m * binom (3 * m - 1) (m - 1) + m * binom (3 * m - 1) (m - 1) := by
      have : 2 * m = m + m := by omega
      rw [this, Nat.add_mul]
    exact this
  exact (Nat.eq_of_mul_eq_mul_left (by omega) h3).symm
