-- Prove2me | solution 1 for AesGcmAllKenc256.Wr.perm_e256
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:55:30.703897+00:00
-- url     : https://prove2.me/submissions/d57a3414-c393-47e7-9288-676c92252885

import Mathlib.Tactic.IntervalCases
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_50.hex_0f.Def_Kd256B002

section
-- module Solutions.AesGcmKencD256.AllKenc256_Run
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

/-! ## `Good` per instruction shape -/


/-! ## Permissions survive stores -/

/-! ## Blocks with base registers

A block's memory accesses are addressed from base registers (or `sp`) that change only by the
post-increments of the accesses themselves. `Sim` collects the accesses relative to the entry
state. -/

theorem Wr.perm_e256_oai {s : State} {b : Option (BitVec 5)} {o len n : Nat} (h : Wr s.mem (baseVal s b) n)
    (hl : o + len ≤ n) : Perm0 s ⟨b, o, len, true⟩ := h o len hl

end AesGcmAllKenc256
end

theorem solution : type_of% @AesGcmAllKenc256.Wr.perm_e256_oai := @AesGcmAllKenc256.Wr.perm_e256_oai
