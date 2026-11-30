-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.cover_m5D9p4_c97
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:46:17.618752+00:00
-- url     : https://prove2.me/submissions/2dad7662-cdde-491f-82f8-0ecea7d57fb4

import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_e2.hex_41.Def_PinwheelDensity_ExactRange_CoverCodec
import Definitions.hex_c3.hex_74.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_all
import Theorems.hex_c2.hex_fa.Thm_PinwheelDensity_ExactRange_Cover_chunk_sound
import Theorems.hex_d9.hex_50.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p4_all
import Definitions.hex_7a.hex_f8.Def_PinwheelDensity_ExactRange_Tree_m5D9p4_c97

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace PinwheelDensity.ExactRange.Cover

def chHoles_m5D9p4_c97 : List Region :=
  []

end PinwheelDensity.ExactRange.Cover

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution :
    Covered RatSchedulable
    ⟨9, 13, 15, false⟩
    [(⟨127, 800, true⟩, ⟨51, 320, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨47, 414, true⟩, ⟨1, 5, false⟩), (⟨3, 28, true⟩, ⟨1, 5, false⟩), (⟨1, 12, true⟩, ⟨1, 5, false⟩), (⟨1, 75, true⟩, ⟨1, 15, false⟩), (⟨1, 74, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 24, false⟩)] := by
  refine chunk_sound _ certM5D9p4All certOK_m5D9p4_all chHoles_m5D9p4_c97 ?_
    tree_m5D9p4_c97
    _ (by decide +kernel)
  simp [chHoles_m5D9p4_c97]
