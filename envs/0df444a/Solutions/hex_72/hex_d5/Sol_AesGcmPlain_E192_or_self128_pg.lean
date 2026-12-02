-- Prove2me | solution 1 for AesGcmPlain.E192.or_self128_pg
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:46:32.057626+00:00
-- url     : https://prove2.me/submissions/73a3e805-8ce7-455b-b157-eebb3b46865e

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

section
-- module Solutions.AesGcmDebianAllPlainF.E192.TailRun
/-! # The segments of the enc-128 tail -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.E192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj Sp80038D Fips197 AesGcmPlain

attribute [local irreducible] Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

section
variable {pl : Placement}
  {ex : String → Option (State → State)}
  {m0 : Memory}
  {R : BitVec 5 → BitVec 64}

theorem or_self128_pg_oai (v : BitVec 128) : v ||| v = v := BitVec.or_self

end

end AesGcmPlain.E192
end

theorem solution : type_of% @AesGcmPlain.E192.or_self128_pg_oai := @AesGcmPlain.E192.or_self128_pg_oai
