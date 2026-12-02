-- Prove2me | solution 1 for AesGcmKdw192.sub_off_dd
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:02:51.184161+00:00
-- url     : https://prove2.me/submissions/08a09fd9-a4a8-4521-9c44-f0e7750b7d53

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics

section
-- module Solutions.AesGcmDebianAllKdecC.K192.TRunTS
/-! # The tail of the dec-192 kernel: `TStart` (`+0xbe0 … +0xc14`) and its branch -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj Sp80038D Fips197

attribute [local irreducible] Arm64.Memory.read128 Arm64.polyMul

theorem sub_off_dd_oai (a : BitVec 64) (n m : Nat) (h : m ≤ n) :
    (a + BitVec.ofNat 64 n) - (a + BitVec.ofNat 64 m) = BitVec.ofNat 64 (n - m) := by
  have e : BitVec.ofNat 64 n = BitVec.ofNat 64 m + BitVec.ofNat 64 (n - m) := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [e, ← BitVec.add_assoc, BitVec.add_comm (a + BitVec.ofNat 64 m), BitVec.add_sub_cancel]

end AesGcmKdw192
end

theorem solution : type_of% @AesGcmKdw192.sub_off_dd_oai := @AesGcmKdw192.sub_off_dd_oai
