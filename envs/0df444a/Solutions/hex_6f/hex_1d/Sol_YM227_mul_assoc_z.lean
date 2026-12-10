-- Prove2me | solution 1 for YM227.mul_assoc_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:21:36.24545+00:00
-- url     : https://prove2.me/submissions/3ef9bd54-3662-4562-b24f-b93467b28ff2

import Definitions.hex_9f.hex_d9.Def_Core_851T1K
import Theorems.hex_ba.hex_ad.Thm_YM227_mul_add_z

open YM227

theorem solution (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 =>
    Eq.trans (congrArg (· + a * b) (solution a b c)) (mul_add_z a (b * c) b).symm
