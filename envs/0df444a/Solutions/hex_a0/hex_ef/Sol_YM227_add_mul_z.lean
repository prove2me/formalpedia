-- Prove2me | solution 1 for YM227.add_mul_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:21:02.746159+00:00
-- url     : https://prove2.me/submissions/15ef610c-8217-4a4b-b9df-f02cab6c17cc

import Definitions.hex_9f.hex_d9.Def_Core_851T1K
import Theorems.hex_6c.hex_d9.Thm_YM227_add_assoc_z
import Theorems.hex_01.hex_83.Thm_YM227_succ_mul_z
import Theorems.hex_01.hex_cf.Thm_YM227_zero_mul_z

open YM227

theorem solution (a b c : Nat) : (a + b) * c = a * c + b * c := by
  induction b with
  | zero =>
    exact (congrArg (a * c + ·) (zero_mul_z c)).symm
  | succ k ih =>
    have h1 : (a + (k + 1)) * c = ((a + k) + 1) * c := rfl
    have h2 : ((a + k) + 1) * c = (a + k) * c + c := succ_mul_z (a + k) c
    have h3 : (a * c + k * c) + c = a * c + (k * c + c) := add_assoc_z (a * c) (k * c) c
    have h4 : (k + 1) * c = k * c + c := succ_mul_z k c
    exact Eq.trans h1 (Eq.trans h2 (Eq.trans (congrArg (· + c) ih) (Eq.trans h3 (congrArg (a * c + ·) h4.symm))))
