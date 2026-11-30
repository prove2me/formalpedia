-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.cover_m5D1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:35:10.044512+00:00
-- url     : https://prove2.me/submissions/a4710a40-6859-42cb-9b09-df52f9319dcc

import Definitions.hex_1a.hex_64.Def_PinwheelDensity_ExactRange_Cert_m5D1
import Theorems.hex_c2.hex_fa.Thm_PinwheelDensity_ExactRange_Cover_chunk_sound

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem certOK_m5D1 : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D1 = true := by decide +kernel

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution : Covered RatSchedulable ⟨1, 13, 15, false⟩ (fullR 1 1 5) :=
  chunk_sound _ certM5D1 certOK_m5D1 [] (by simp)
    (.box 0)
    _ (by decide +kernel)
