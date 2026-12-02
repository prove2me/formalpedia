-- Prove2me | solution 1 for AesGcmPlain.D128.stp_128_pd
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:48:26.790024+00:00
-- url     : https://prove2.me/submissions/d195e8b6-ec83-4265-8065-bdb3c9cb9b90

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.List.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_cb.hex_7b.Def_PlnD000
import Theorems.hex_4a.hex_33.Thm_AesGcmAllFw_hi_append_pd
import Theorems.hex_c7.hex_30.Thm_AesGcmAllFw_lo_append_pd

section
-- module Solutions.AesGcmDebianAllPlainD.D128.Tail
/-! # The tail of the dec-128 kernel: invariant between its segments

`TC k m`: `m ∈ {1,…,4}` tail blocks still to be stored (the `k` blocks before the tail written
and hashed), at the segment hashing ciphertext block `N - m` (`C3`, `C2`, `C1` or `F1`, text
20164, 20228, 20300, 20376): that ciphertext block raw in `v5`, its plaintext pending in `x7:x6`
(stored by the segment), the AES states of the later blocks in `v(4 - m + i)`, `v8` the
accumulator for the first tail block (else `0`), the Karatsuba sums of the tail blocks before it
in `v9`, `v10`, `v11`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D128

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- An `stp` of two words is a 128-bit store. -/
theorem stp_128_pd_oai (m : Memory) (a l h : BitVec 64) :
    (m.write64 a l).write64 (a + 8#64) h = m.write128 a (h ++ l) := by
  show _ = (m.write64 a (lo (h ++ l))).write64 (a + 8#64) (hi (h ++ l))
  rw [lo_append_pd, hi_append_pd]

end

end AesGcmPlain.D128
end

theorem solution : type_of% @AesGcmPlain.D128.stp_128_pd_oai := @AesGcmPlain.D128.stp_128_pd_oai
