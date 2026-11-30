-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.cover_m4D7_c1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:28:36.616251+00:00
-- url     : https://prove2.me/submissions/5d2cd109-fc9b-4b46-b1de-99b35e9c2a54

import Definitions.hex_24.hex_f1.Def_PinwheelDensity_ExactRange_Cert_m4D7_c1
import Definitions.hex_e2.hex_41.Def_PinwheelDensity_ExactRange_CoverCodec
import Theorems.hex_c2.hex_fa.Thm_PinwheelDensity_ExactRange_Cover_chunk_sound

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem certOK_m4D7_c1 : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D7_c1 = true := by decide +kernel

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution :
    Covered RatSchedulable
    ⟨7, 17, 20, false⟩
    [(⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 8, false⟩), (⟨1, 8, false⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨40, 459, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩)] :=
  chunk_sound _ certM4D7_c1 certOK_m4D7_c1 [] (by simp)
    (bx 0)
    _ (by decide +kernel)
