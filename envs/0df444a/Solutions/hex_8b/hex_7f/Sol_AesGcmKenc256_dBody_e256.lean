-- Prove2me | solution 1 for AesGcmKenc256.dBody_e256
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T20:32:40.480054+00:00
-- url     : https://prove2.me/submissions/ff4a349b-b9de-424b-8b77-a50df835963c

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_b6.hex_88.Def_Ke256B000
import Definitions.hex_55.hex_2d.Def_Ke256B001

section
-- module Solutions.AesGcmKencC256.Kenc256_BodyChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKenc256
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

theorem dBody_e256_oai : wBody.map decode = iBody.map some := by decide +kernel

end AesGcmKenc256
end

theorem solution : type_of% @AesGcmKenc256.dBody_e256_oai := @AesGcmKenc256.dBody_e256_oai
