-- Prove2me | solution 1 for AesGcmPlain.D256.accMp_snoc_pd
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:57:55.997822+00:00
-- url     : https://prove2.me/submissions/2ed1e35e-bb49-4412-87c2-d5da0f44eb46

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

section
-- module Solutions.AesGcmDebianAllPlainD.D256.TailAcc
/-! # The GHASH accumulators of the dec-128 tail (`+0x814 … +0x8e8`)

The tail hashes its `r ≤ 4` blocks with the powers `H^r … H^1`; after some of them, with `m` still to
come, the three Karatsuba sums are `accLp H m cs`, `accHp H m cs`, `accMp H m cs` (as `accL` etc.,
each power raised by `m`). Each of `C3`, `C2`, `C1` adds one block, with the power `4`, `3`, `2`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D256

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

theorem accMp_snoc_pd_oai (H : BitVec 128) (m : Nat) (c : BitVec 128) : ∀ cs,
    accMp H m (cs ++ [c]) = accMp H (m + 1) cs ^^^
      pm (lo c ^^^ hi c) (lo (tw H (m + 1)) ^^^ hi (tw H (m + 1)))
  | [] => by simp only [List.nil_append, accMp, List.length_nil, BitVec.xor_zero, BitVec.zero_xor,
      Nat.zero_add, Nat.add_comm 1 m]; exact BitVec.xor_comm _ _
  | d :: cs => by
    simp only [List.cons_append, accMp, List.length_append, List.length_cons, List.length_nil,
      accMp_snoc_pd_oai H m c cs, BitVec.xor_assoc]
    rw [show cs.length + (0 + 1) + 1 + m = cs.length + 1 + (m + 1) by omega]

end AesGcmPlain.D256
end

theorem solution : type_of% @AesGcmPlain.D256.accMp_snoc_pd_oai := @AesGcmPlain.D256.accMp_snoc_pd_oai
