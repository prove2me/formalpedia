-- Prove2me | solution 3 for DeletedPrimes.sfreeFun_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:37:38.146636+00:00
-- url     : https://prove2.me/submissions/c399622d-19be-4de5-bbaa-cafb89713f04

import Definitions.hex_01.hex_f7.Def_DeletedPrimes_Basic
import Definitions.hex_4e.hex_97.Def_DeletedPrimes_Legendre
set_option autoImplicit false
open Real Filter Topology
open DeletedPrimes
noncomputable section
open Classical
variable {S : Set ℕ}
theorem solution (n : ℕ) : sfreeFun S n = if n ≠ 0 ∧ SFree S n then 1 else 0 := by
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
  | (try unfold sfreeFun; try unfold SFree; first | rfl | simp_all | ring | omega | grind | aesop)
