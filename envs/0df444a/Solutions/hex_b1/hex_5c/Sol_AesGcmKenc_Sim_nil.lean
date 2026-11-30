-- Prove2me | solution 1 for AesGcmKenc.Sim.nil
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T20:32:58.74096+00:00
-- url     : https://prove2.me/submissions/a62a97cd-b149-45b4-8fbc-ba2a21606ca5

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_85.hex_fb.Def_Ke128B000

section
-- module Solutions.AesGcmKencC128.Kenc_Run
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AesGcmKenc

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

/-! ## `Good` per instruction shape -/


/-! ## Permissions survive stores -/

/-! ## Blocks with base registers

A block's memory accesses are addressed from base registers (or `sp`) that change only by the
post-increments of the accesses themselves. `Sim` collects the accesses relative to the entry
state. -/

theorem Sim.nil_oai (B : List (BitVec 5)) (d : BitVec 5 → Nat) : Sim B [] d d [] := ⟨rfl, rfl⟩

end AesGcmKenc
end

theorem solution : type_of% @AesGcmKenc.Sim.nil_oai := @AesGcmKenc.Sim.nil_oai
