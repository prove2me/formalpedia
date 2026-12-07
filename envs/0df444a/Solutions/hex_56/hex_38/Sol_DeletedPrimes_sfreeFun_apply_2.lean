-- Prove2me | solution 2 for DeletedPrimes.sfreeFun_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:55:49.060278+00:00
-- url     : https://prove2.me/submissions/3dfa323d-51a2-48a3-84f5-e7afb44d83ac

import Definitions.hex_01.hex_f7.Def_DeletedPrimes_Basic
import Definitions.hex_4e.hex_97.Def_DeletedPrimes_Legendre
set_option autoImplicit false
open Real Filter Topology
open DeletedPrimes
noncomputable section
open Classical
variable {S : Set ℕ}
theorem solution (n : ℕ) : sfreeFun S n = if n ≠ 0 ∧ SFree S n then 1 else 0 := by 
  rfl
