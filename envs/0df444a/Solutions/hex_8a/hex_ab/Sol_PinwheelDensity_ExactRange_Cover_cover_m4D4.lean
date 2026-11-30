-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.cover_m4D4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:30:43.123381+00:00
-- url     : https://prove2.me/submissions/bdb3fced-fe55-4031-a1ec-2f96e7a257d2

import Definitions.hex_f4.hex_b5.Def_PinwheelDensity_ExactRange_Cert_m4D4
import Theorems.hex_c2.hex_fa.Thm_PinwheelDensity_ExactRange_Cover_chunk_sound

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem certOK_m4D4 : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D4 = true := by decide +kernel

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution : Covered RatSchedulable ⟨4, 17, 20, false⟩ (fullR 4 1 4) :=
  chunk_sound _ certM4D4 certOK_m4D4 [] (by simp)
    (.box 0)
    _ (by decide +kernel)
