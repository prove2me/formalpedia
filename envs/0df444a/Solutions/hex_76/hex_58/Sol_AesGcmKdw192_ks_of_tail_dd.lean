-- Prove2me | solution 1 for AesGcmKdw192.ks_of_tail_dd
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:24:45.484741+00:00
-- url     : https://prove2.me/submissions/1d2f433f-3999-4725-903b-00d58fbe2358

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
import Definitions.hex_ac.hex_4e.Def_KdwD000

section
-- module Solutions.AesGcmDebianAllKdecC.K192.TRunTS
/-! # The tail of the dec-192 kernel: `TStart` (`+0xbe0 … +0xc14`) and its branch -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem ks_of_tail_dd_oai {k : Nat} {s : State} (I : TailIn pl ex g m0 k s) (j : Nat) (hj : j < 8)
    (hjN : k + j < g.N) : KS g m0 (s.vregs.regs (BitVec.ofNat 5 j)) (k + j) :=
  fun p => I.keystream j hj p hjN

end

end AesGcmKdw192
end

theorem solution : type_of% @AesGcmKdw192.ks_of_tail_dd_oai := @AesGcmKdw192.ks_of_tail_dd_oai
