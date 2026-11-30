-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.cover_m5D7b_c1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:05:11.720474+00:00
-- url     : https://prove2.me/submissions/4d5f77ac-f5ea-4c5d-beac-8d0ffbc8c5e3

import Definitions.hex_05.hex_1d.Def_PinwheelDensity_ExactRange_Cert_m5D7b_c1
import Definitions.hex_e2.hex_41.Def_PinwheelDensity_ExactRange_CoverCodec
import Theorems.hex_c2.hex_fa.Thm_PinwheelDensity_ExactRange_Cover_chunk_sound

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem certOK_m5D7b_c1 : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D7b_c1 = true := by decide +kernel

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution :
    Covered RatSchedulable
    ⟨7, 13, 15, false⟩
    [(⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 10, false⟩), (⟨1, 15, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩)] :=
  chunk_sound _ certM5D7b_c1 certOK_m5D7b_c1 [] (by simp)
    (bx 0)
    _ (by decide +kernel)
