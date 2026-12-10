-- Prove2me | solution 1 for YM227.mul_add_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:20:29.001153+00:00
-- url     : https://prove2.me/submissions/7cc8b2e2-d8f4-43b6-9cfd-fbe94636ca36

import Definitions.hex_9f.hex_d9.Def_Core_851T1K
import Theorems.hex_6c.hex_d9.Thm_YM227_add_assoc_z

open YM227

theorem solution (a b : Nat) : ∀ c : Nat, a * (b + c) = a * b + a * c
  | 0 => rfl
  | c + 1 => Eq.trans (congrArg (· + a) (solution a b c)) (add_assoc_z (a * b) (a * c) a)
