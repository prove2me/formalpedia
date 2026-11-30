-- Prove2me | solution 1 for AesGcmKenc256.Rd.perm_e256
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T20:33:04.995516+00:00
-- url     : https://prove2.me/submissions/b5f3745e-bfdd-4343-94da-869f1a3c391f

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_b6.hex_88.Def_Ke256B000

section
-- module Solutions.AesGcmKencC256.Kenc256_Run
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AesGcmKenc256

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

/-! ## `Good` per instruction shape -/


/-! ## Permissions survive stores -/

/-! ## Blocks with base registers

A block's memory accesses are addressed from base registers (or `sp`) that change only by the
post-increments of the accesses themselves. `Sim` collects the accesses relative to the entry
state. -/

theorem Rd.perm_e256_oai {s : State} {b : Option (BitVec 5)} {o len n : Nat} (h : Rd s.mem (baseVal s b) n)
    (hl : o + len ≤ n) : Perm0 s ⟨b, o, len, false⟩ := h o len hl

end AesGcmKenc256
end

theorem solution : type_of% @AesGcmKenc256.Rd.perm_e256_oai := @AesGcmKenc256.Rd.perm_e256_oai
