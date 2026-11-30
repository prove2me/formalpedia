-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.cover_m4D7_c6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:28:38.13822+00:00
-- url     : https://prove2.me/submissions/d57cf776-38ed-424e-ba9d-28e57b30099d

import Definitions.hex_a9.hex_59.Def_PinwheelDensity_ExactRange_Cert_m4D7_c6
import Definitions.hex_e2.hex_41.Def_PinwheelDensity_ExactRange_CoverCodec
import Theorems.hex_c2.hex_fa.Thm_PinwheelDensity_ExactRange_Cover_chunk_sound

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem certOK_m4D7_c6 : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D7_c6 = true := by decide +kernel

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution :
    Covered RatSchedulable
    ⟨7, 17, 20, false⟩
    [(⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨3, 20, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨40, 459, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨2, 27, false⟩), (⟨0, 1, true⟩, ⟨1, 14, true⟩)] :=
  chunk_sound _ certM4D7_c6 certOK_m4D7_c6 [] (by simp)
    (bx 0)
    _ (by decide +kernel)
