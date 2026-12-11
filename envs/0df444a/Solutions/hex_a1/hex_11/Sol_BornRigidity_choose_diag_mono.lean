-- Prove2me | solution 1 for BornRigidity.choose_diag_mono
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:33:35.567573+00:00
-- url     : https://prove2.me/submissions/944afda3-7b26-4e94-8710-0ec02fbc08d8

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA
import Theorems.hex_be.hex_4e.Thm_BornRigidity_choose_absorb

open BornRigidity

theorem solution (d k : Nat) (hd : d >= 2) :
    choose (d + k - 2) k <= choose (d + k - 1) (k + 1) := by
  have h_eq : d + k - 1 = (d + k - 2) + 1 := by omega
  rw [h_eq]
  have habs := choose_absorb (d + k - 2) k
  have hle : (k + 1) * choose (d + k - 2) k <= (d + k - 2 + 1) * choose (d + k - 2) k :=
    Nat.mul_le_mul_right _ (by omega)
  rw [← habs] at hle
  exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos k)
