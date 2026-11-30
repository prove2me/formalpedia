-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.cover_m4D5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:31:28.635477+00:00
-- url     : https://prove2.me/submissions/79bc7b81-1d65-4303-be0e-434a807cf098

import Definitions.hex_c1.hex_39.Def_PinwheelDensity_ExactRange_Cert_m4D5
import Theorems.hex_c2.hex_fa.Thm_PinwheelDensity_ExactRange_Cover_chunk_sound

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem certOK_m4D5 : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D5 = true := by decide +kernel

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution : Covered RatSchedulable ⟨5, 17, 20, false⟩ (fullR 5 1 4) :=
  chunk_sound _ certM4D5 certOK_m4D5 [] (by simp)
    (.split 3 1 8 false (.box 25) (.split 2 1 7 false (.box 62) (.split 4 1 11 false (.split 2 2 11 false (.box 1) (.split 1 1 5 true (.box 4) (.split 2 1 5 true (.split 4 1 15 false (.box 9) (.split 1 1 5 false (.box 29) (.split 0 2 9 false (.box 16) (.split 3 1 6 true (.split 4 1 12 false (.box 17) (.split 3 2 15 false (.box 13) (.split 0 4 17 false (.box 6) (.split 1 3 14 true (.split 0 1 4 true (.box 22) (.box 5)) (.box 60))))) (.split 4 1 14 false (.box 24) (.split 2 3 16 false (.box 31) (.box 8))))))) (.split 1 1 5 false (.split 3 1 5 true (.box 29) (.box 24)) (.split 3 1 6 true (.split 4 1 12 false (.split 2 1 4 true (.box 17) .empty) (.split 0 2 9 false (.box 16) (.split 0 3 13 false (.box 63) (.box 12)))) (.split 3 1 6 false (.split 1 1 4 true (.box 61) .empty) (.split 0 2 9 false (.box 16) (.split 0 3 13 false (.box 8) (.split 1 2 9 true (.split 0 1 4 true (.box 56) (.split 3 3 16 false (.box 11) (.box 3))) (.split 0 4 17 false (.box 10) (.split 3 2 11 true (.box 19) (.split 2 4 19 false (.box 26) (.box 18))))))))))))) (.split 1 2 11 false (.box 14) (.split 2 1 6 true (.split 1 1 4 true (.box 57) .empty) (.split 0 1 5 false (.box 0) (.split 0 3 14 false (.split 4 1 7 false (.box 59) (.split 2 1 6 false (.box 20) (.split 3 2 13 false (.box 27) (.box 23)))) (.split 4 1 10 false (.split 1 1 5 true (.box 4) (.split 0 2 9 false (.box 16) (.split 2 2 11 true (.split 0 3 13 true (.box 15) (.split 0 1 4 true (.box 2) (.split 1 3 14 false (.box 5) (.box 13)))) (.split 0 4 17 false (.split 2 1 5 true (.box 6) (.box 12)) (.split 1 3 14 false (.box 5) (.box 28)))))) (.split 3 2 15 false (.split 0 3 13 false (.box 63) (.split 2 1 5 true (.split 0 1 4 true (.box 28) (.split 1 1 5 true (.box 58) (.box 5))) .empty)) (.split 4 1 9 false (.split 0 2 9 false (.box 16) (.split 3 2 13 false (.split 0 3 13 false (.box 63) (.split 2 1 6 false (.box 21) (.split 1 1 5 true (.box 58) (.split 1 3 14 true (.box 22) (.box 2))))) (.split 1 1 5 true (.box 30) (.box 2)))) (.split 3 2 13 false (.split 0 3 13 false (.box 63) (.split 2 1 6 false (.box 21) (.split 1 1 5 true (.split 4 2 15 false (.box 58) (.box 12)) (.box 12)))) (.split 4 1 8 true (.split 1 1 5 true (.box 30) (.box 15)) (.split 4 2 15 false (.box 58) (.box 7))))))))))))))
    _ (by decide +kernel)
