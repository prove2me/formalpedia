-- Prove2me | solution 1 for AesGcmAllKenc256.RdT.perm_e256
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:55:27.820155+00:00
-- url     : https://prove2.me/submissions/37639192-4562-4726-b4fa-2dabf1c6afa4

import Mathlib.Tactic.IntervalCases
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_50.hex_0f.Def_Kd256B002

section
-- module Solutions.AesGcmKencD256.AllKenc256_LoopChain
/-! # `chainBody` / `chainTail` with the table readable only at `[x3 + 32, x3 + 224)`

The contract owns `Xi` (16 bytes) and the table from `Xi + 32`; the 16 bytes between are not
owned, and neither segment reads them. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem RdT.perm_e256_oai {s : State} {b : Option (BitVec 5)} {o len : Nat} (h : RdT s.mem (baseVal s b))
    (h1 : 32 ≤ o) (h2 : o + len ≤ 224) : Perm0 s ⟨b, o, len, false⟩ := h o len h1 h2


end AesGcmAllKenc256
end

theorem solution : type_of% @AesGcmAllKenc256.RdT.perm_e256_oai := @AesGcmAllKenc256.RdT.perm_e256_oai
