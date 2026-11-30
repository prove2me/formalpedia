-- Prove2me | solution 1 for AesGcmKdw192.toInt_rem
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T18:13:30.712432+00:00
-- url     : https://prove2.me/submissions/3ad9273d-594a-423f-af6c-cdbc5f9b3c2e

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics

section
-- module Solutions.AesGcmDebianKdec.Run2
/-! # Running segments up to a continuation, and the branches -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdw

open Arm64 Arm64.Obj AesGcmDebian

/-! ## The signed conditions after `cmp a, b` -/

/-- Signed and natural order agree below `2^63`. -/
theorem toInt_small (a : BitVec 64) (h : a.toNat < 2 ^ 63) : a.toInt = a.toNat := by
  rw [BitVec.toInt_eq_toNat_cond, if_pos (by omega)]

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianKdec.K192.TRunTS
/-! # The tail of the dec-192 kernel: `TStart` (`+0xbe0 … +0xc14`) and its branch -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw192

open Arm64 Arm64.Obj AesGcmDebian Sp80038D Fips197 AesGcmKdw

attribute [local irreducible] Arm64.Memory.read128 Arm64.polyMul

theorem toInt_rem_oai (r : Nat) (h : r ≤ 8) : (BitVec.ofNat 64 (16 * r)).toInt = 16 * r := by
  rw [toInt_small _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  push_cast; ring

end AesGcmKdw192
end

theorem solution : type_of% @AesGcmKdw192.toInt_rem_oai := @AesGcmKdw192.toInt_rem_oai
