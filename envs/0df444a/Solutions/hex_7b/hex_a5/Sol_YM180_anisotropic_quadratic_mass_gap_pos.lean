-- Prove2me | solution 1 for YM180.anisotropic_quadratic_mass_gap_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:42:27.555241+00:00
-- url     : https://prove2.me/submissions/426153b4-3169-4cfb-9703-a58a721feb7d

import Theorems.hex_30.hex_05.Thm_YM180_add_lt_add_left_c
import Theorems.hex_15.hex_75.Thm_YM180_add_mul_c
import Theorems.hex_1b.hex_03.Thm_YM180_lt_sub_of_add_lt_c
import Theorems.hex_55.hex_6d.Thm_YM180_mul_assoc_c
import Theorems.hex_26.hex_af.Thm_YM180_mul_lt_mul_left_c

open YM180

theorem solution (A0 A1 A2 D : Nat)
    (hA2 : 0 < A2) (hsum : A0 + A1 + A2 < D) :
    (A1 + 2 * A2) * (A1 + 2 * A2) < A1 * A1 + 4 * A2 * (D - A0) := by
  -- Step 1: A1 + A2 < D - A0
  have h1 : A1 + A2 < D - A0 := by
    have hre : (A1 + A2) + A0 < D := by
      rw [Nat.add_comm (A1 + A2) A0, ← Nat.add_assoc A0 A1 A2]
      exact hsum
    exact lt_sub_of_add_lt_c hre
  -- Step 2: 4 * A2 > 0
  have h4A2 : 0 < 4 * A2 := mul_lt_mul_left_c (Nat.zero_lt_succ 3) hA2
  -- Step 3: 4 * A2 * (A1 + A2) < 4 * A2 * (D - A0)
  have h2 : 4 * A2 * (A1 + A2) < 4 * A2 * (D - A0) := mul_lt_mul_left_c h4A2 h1
  -- Step 4: Expand (A1 + 2*A2)^2 = A1*A1 + 4*A2*(A1 + A2)
  have hexp : (A1 + 2 * A2) * (A1 + 2 * A2) = A1 * A1 + 4 * A2 * (A1 + A2) := by
    rw [add_mul_c A1 (2 * A2) (A1 + 2 * A2)]
    rw [Nat.mul_add A1 A1 (2 * A2), Nat.mul_add (2 * A2) A1 (2 * A2)]
    rw [Nat.add_assoc (A1 * A1) (A1 * (2 * A2))]
    have hmid : A1 * (2 * A2) + ((2 * A2) * A1 + (2 * A2) * (2 * A2)) = 4 * A2 * (A1 + A2) := by
      rw [← Nat.add_assoc (A1 * (2 * A2)) ((2 * A2) * A1) ((2 * A2) * (2 * A2))]
      rw [Nat.mul_comm A1 (2 * A2)]
      have h_two : (2 * A2) * A1 + (2 * A2) * A1 = (4 * A2) * A1 := by
        rw [← add_mul_c (2 * A2) (2 * A2) A1, ← add_mul_c 2 2 A2]
      have h_sq : (2 * A2) * (2 * A2) = (4 * A2) * A2 := by
        rw [← mul_assoc_c (2 * A2) 2 A2, Nat.mul_comm (2 * A2) 2, ← mul_assoc_c 2 2 A2]
      rw [h_two, h_sq, ← Nat.mul_add (4 * A2) A1 A2]
    rw [hmid]
  rw [hexp]
  exact add_lt_add_left_c h2 (A1 * A1)
