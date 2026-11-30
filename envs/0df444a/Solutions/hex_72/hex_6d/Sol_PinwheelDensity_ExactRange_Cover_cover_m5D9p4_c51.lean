-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.cover_m5D9p4_c51
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:14:27.874661+00:00
-- url     : https://prove2.me/submissions/fe9afe47-8d27-45fb-9e94-3eb26de3f8f6

import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_e2.hex_41.Def_PinwheelDensity_ExactRange_CoverCodec
import Definitions.hex_c3.hex_74.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_all
import Theorems.hex_c2.hex_fa.Thm_PinwheelDensity_ExactRange_Cover_chunk_sound
import Theorems.hex_d9.hex_50.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p4_all
import Definitions.hex_27.hex_8a.Def_PinwheelDensity_ExactRange_Tree_m5D9p4_c51

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace PinwheelDensity.ExactRange.Cover

def chHoles_m5D9p4_c51 : List Region :=
  []

end PinwheelDensity.ExactRange.Cover

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution :
    Covered RatSchedulable
    ⟨9, 13, 15, false⟩
    [(⟨31, 200, true⟩, ⟨249, 1600, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨3, 32, true⟩, ⟨8, 75, false⟩), (⟨33, 400, true⟩, ⟨1, 5, false⟩), (⟨5, 72, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 16, false⟩), (⟨0, 1, true⟩, ⟨1, 24, false⟩)] := by
  refine chunk_sound _ certM5D9p4All certOK_m5D9p4_all chHoles_m5D9p4_c51 ?_
    tree_m5D9p4_c51
    _ (by decide +kernel)
  simp [chHoles_m5D9p4_c51]
