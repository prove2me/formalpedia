-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.cover_m5D7_c5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:39:17.303884+00:00
-- url     : https://prove2.me/submissions/33843cd2-d232-4d28-a475-27e043f9cca7

import Definitions.hex_0e.hex_18.Def_PinwheelDensity_ExactRange_Cert_m5D7_c5
import Theorems.hex_c2.hex_fa.Thm_PinwheelDensity_ExactRange_Cover_chunk_sound

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem certOK_m5D7_c5 : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D7_c5 = true := by decide +kernel

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution :
    Covered RatSchedulable
    ⟨7, 13, 15, false⟩
    [(⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 9, false⟩), (⟨1, 10, true⟩, ⟨1, 5, false⟩), (⟨1, 14, true⟩, ⟨1, 5, false⟩), (⟨1, 14, false⟩, ⟨1, 5, false⟩), (⟨1, 20, true⟩, ⟨1, 5, false⟩)] :=
  chunk_sound _ certM5D7_c5 certOK_m5D7_c5 [] (by simp)
    (.box 0)
    _ (by decide +kernel)
