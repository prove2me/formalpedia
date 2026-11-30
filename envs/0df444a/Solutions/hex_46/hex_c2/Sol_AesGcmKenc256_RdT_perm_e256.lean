-- Prove2me | solution 1 for AesGcmKenc256.RdT.perm_e256
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T20:33:06.286906+00:00
-- url     : https://prove2.me/submissions/e936e424-91fb-4c5f-8b84-abc7219d370c

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_b6.hex_88.Def_Ke256B000

section
-- module Solutions.AesGcmKencC256.Kenc256_LoopChain
/-! # `chainBody` / `chainTail` with the table readable only at `[x3 + 32, x3 + 224)`

The contract owns `Xi` (16 bytes) and the table from `Xi + 32`; the 16 bytes between are not
owned, and neither segment reads them. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc256

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

theorem RdT.perm_e256_oai {s : State} {b : Option (BitVec 5)} {o len : Nat} (h : RdT s.mem (baseVal s b))
    (h1 : 32 ≤ o) (h2 : o + len ≤ 224) : Perm0 s ⟨b, o, len, false⟩ := h o len h1 h2


end AesGcmKenc256
end

theorem solution : type_of% @AesGcmKenc256.RdT.perm_e256_oai := @AesGcmKenc256.RdT.perm_e256_oai
