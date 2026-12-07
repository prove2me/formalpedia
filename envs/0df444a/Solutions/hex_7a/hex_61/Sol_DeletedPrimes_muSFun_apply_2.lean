-- Prove2me | solution 2 for DeletedPrimes.muSFun_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:55:04.785512+00:00
-- url     : https://prove2.me/submissions/017d4f46-f706-4c34-9fca-de0d3d98b14b

import Definitions.hex_01.hex_f7.Def_DeletedPrimes_Basic
import Definitions.hex_4e.hex_97.Def_DeletedPrimes_Legendre
set_option autoImplicit false
open Real Filter Topology
open DeletedPrimes
noncomputable section
open Classical
variable {S : Set ℕ}
theorem solution (n : ℕ) : muSFun S n = muS S n := by 
  rfl
