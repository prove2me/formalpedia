-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.cover_m4D2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:35:15.507057+00:00
-- url     : https://prove2.me/submissions/aefd5c8b-8210-4123-be62-5c7774050fd3

import Definitions.hex_bd.hex_d8.Def_PinwheelDensity_ExactRange_Cert_m4D2
import Theorems.hex_c2.hex_fa.Thm_PinwheelDensity_ExactRange_Cover_chunk_sound

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem certOK_m4D2 : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D2 = true := by decide +kernel

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution : Covered RatSchedulable ⟨2, 17, 20, false⟩ (fullR 2 1 4) :=
  chunk_sound _ certM4D2 certOK_m4D2 [] (by simp)
    (.box 0)
    _ (by decide +kernel)
