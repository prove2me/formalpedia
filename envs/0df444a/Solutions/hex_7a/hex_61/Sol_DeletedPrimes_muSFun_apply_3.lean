-- Prove2me | solution 3 for DeletedPrimes.muSFun_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:37:28.755164+00:00
-- url     : https://prove2.me/submissions/8b5c99eb-d2c9-4eae-9b27-351e235ad263

import Definitions.hex_01.hex_f7.Def_DeletedPrimes_Basic
import Definitions.hex_4e.hex_97.Def_DeletedPrimes_Legendre
set_option autoImplicit false
open Real Filter Topology
open DeletedPrimes
noncomputable section
open Classical
variable {S : Set ℕ}
theorem solution (n : ℕ) : muSFun S n = muS S n := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold muSFun; try unfold muS; first | rfl | simp_all | ring | omega | grind | aesop)
