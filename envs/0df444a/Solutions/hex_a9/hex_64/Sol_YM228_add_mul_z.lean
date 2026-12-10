-- Prove2me | solution 1 for YM228.add_mul_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:20:12.802158+00:00
-- url     : https://prove2.me/submissions/6230794f-2b6b-40bd-aee3-d73fe590637a

import Theorems.hex_cc.hex_a6.Thm_YM228_add_assoc_z
import Theorems.hex_5b.hex_7b.Thm_YM228_succ_mul_z
import Theorems.hex_3d.hex_ab.Thm_YM228_zero_mul_z

open YM228

theorem solution (a b c : Nat) : (a + b) * c = a * c + b * c := by
  induction b with
  | zero => exact (congrArg (a * c + ·) (zero_mul_z c)).symm
  | succ k ih =>
    have h1 : (a + (k + 1)) * c = ((a + k) + 1) * c := rfl
    have h2 : ((a + k) + 1) * c = (a + k) * c + c := succ_mul_z (a + k) c
    have h3 : (a * c + k * c) + c = a * c + (k * c + c) := add_assoc_z (a * c) (k * c) c
    have h4 : (k + 1) * c = k * c + c := succ_mul_z k c
    exact Eq.trans h1 (Eq.trans h2 (Eq.trans (congrArg (· + c) ih) (Eq.trans h3 (congrArg (a * c + ·) h4.symm))))
