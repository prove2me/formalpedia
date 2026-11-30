-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.cover_m5D7_c0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:41:17.726244+00:00
-- url     : https://prove2.me/submissions/3f0e94b9-17dc-42b4-a16f-ea5a4c7aa1cd

import Definitions.hex_d1.hex_2a.Def_PinwheelDensity_ExactRange_Cert_m5D7_c0
import Theorems.hex_c2.hex_fa.Thm_PinwheelDensity_ExactRange_Cover_chunk_sound

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem certOK_m5D7_c0 : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D7_c0 = true := by decide +kernel

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution :
    Covered RatSchedulable
    ⟨7, 13, 15, false⟩
    [(⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 15, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩)] :=
  chunk_sound _ certM5D7_c0 certOK_m5D7_c0 [] (by simp)
    (.box 0)
    _ (by decide +kernel)
