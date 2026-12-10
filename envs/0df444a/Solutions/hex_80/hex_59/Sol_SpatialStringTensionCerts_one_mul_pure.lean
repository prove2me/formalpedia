-- Prove2me | solution 1 for SpatialStringTensionCerts.one_mul_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:07:06.545322+00:00
-- url     : https://prove2.me/submissions/a1dd9b3a-8238-4123-982b-0ef30417192a

import Definitions.hex_32.hex_c8.Def_SpatialStringTensionCerts_9E8SKH

open SpatialStringTensionCerts

theorem solution (n : Nat) : n = 1 * n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih
