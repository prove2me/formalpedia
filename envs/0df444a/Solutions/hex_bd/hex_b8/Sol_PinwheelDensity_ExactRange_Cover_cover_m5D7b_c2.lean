-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.cover_m5D7b_c2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:05:22.272452+00:00
-- url     : https://prove2.me/submissions/8b890f16-dab7-4acb-a717-5241d5ed84d0

import Definitions.hex_d9.hex_bb.Def_PinwheelDensity_ExactRange_Cert_m5D7b_c2
import Definitions.hex_e2.hex_41.Def_PinwheelDensity_ExactRange_CoverCodec
import Theorems.hex_c2.hex_fa.Thm_PinwheelDensity_ExactRange_Cover_chunk_sound

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem certOK_m5D7b_c2 : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D7b_c2 = true := by decide +kernel

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution :
    Covered RatSchedulable
    ⟨7, 13, 15, false⟩
    [(⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨1, 10, true⟩, ⟨1, 5, false⟩), (⟨1, 15, true⟩, ⟨1, 14, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩)] :=
  chunk_sound _ certM5D7b_c2 certOK_m5D7b_c2 [] (by simp)
    (sT 3 1 7 (bx 10) (sF 3 1 7 (bx 9) (sF 2 2 13 (bx 22) (sF 5 1 20 (sT 3 1 5 (bx 57) .empty) (sF 6 1 23 (sF 2 4 23 (bx 1) (sF 3 3 19 (sF 5 1 19 (bx 14) (sF 6 1 24 (sT 2 1 5 (bx 62) (bx 25)) (sF 3 3 20 (sT 2 1 5 (bx 30) .empty) (sF 1 2 11 (bx 21) (sT 2 3 16 (sT 3 2 13 (bx 18) (sF 0 4 21 (bx 61) (sT 3 3 19 (bx 4) (bx 20)))) .empty))))) (sF 1 2 11 (sT 3 2 11 (bx 21) (sT 5 1 14 (bx 13) .empty)) (sT 3 1 6 (sF 6 1 24 (sT 2 1 5 (bx 62) .empty) (sF 0 4 21 (bx 61) (sF 1 5 27 (bx 2) (bx 20)))) (sT 5 1 16 (sF 6 1 25 (sT 2 1 5 (bx 17) .empty) (bx 59)) (sT 1 1 5 (sT 5 1 14 (bx 13) (sT 3 2 11 (sT 0 1 5 (bx 26) (bx 11)) .empty)) .empty)))))) (sT 2 1 6 (sT 1 1 5 (bx 8) (sF 5 1 18 (bx 54) (bx 30))) (sT 3 1 6 (sF 1 4 23 (bx 15) (sF 0 2 11 (bx 0) (sF 5 1 19 (sF 3 3 19 (bx 14) (sF 2 1 6 (bx 54) (sT 1 2 11 (bx 55) (sF 0 3 16 (bx 16) (sF 1 2 11 (sF 6 1 22 (bx 5) (sT 4 1 14 (bx 2) (sF 2 5 29 (bx 63) (bx 28)))) (sT 6 1 21 (sT 2 3 17 (sT 0 1 5 (bx 29) (bx 7)) (bx 2)) (sT 1 3 16 (sF 2 5 29 (bx 63) (bx 60)) (bx 12)))))))) (sF 6 1 20 (sF 3 3 20 (sT 2 1 5 (bx 30) .empty) (sF 2 1 6 (sF 5 1 18 (bx 54) (sT 1 3 16 (sF 0 5 26 (bx 60) (sT 5 1 15 (sT 0 1 5 (bx 24) (sT 1 2 11 (bx 55) (bx 27))) (sT 4 1 14 (bx 27) (bx 18)))) (sT 3 3 19 (bx 23) (bx 24)))) (sF 1 2 11 (sF 6 1 22 (bx 21) (sF 0 5 26 (sT 2 3 17 (bx 60) (sT 3 2 13 (bx 18) (sT 1 2 11 (bx 55) (sF 0 3 16 (bx 16) (bx 56))))) (sT 3 2 13 (sT 0 1 5 (bx 18) (bx 23)) (sT 1 2 11 (bx 55) (sT 3 3 19 (bx 23) (bx 63)))))) (sT 2 3 17 (sT 1 3 16 (sF 0 5 26 (bx 60) (sT 3 3 19 (bx 23) (bx 63))) (sT 3 3 19 (bx 23) (sT 6 1 21 (bx 29) (bx 12)))) (sT 2 2 11 (sT 3 3 19 (bx 23) (sF 6 1 21 (bx 61) (bx 16))) (sF 6 1 21 (sT 4 1 14 (bx 3) (bx 16)) (bx 16))))))) (sF 2 1 6 (sF 5 1 18 (bx 54) (sT 3 3 19 (sT 1 1 5 (sT 5 1 14 (bx 23) (bx 18)) .empty) (sT 1 2 11 (bx 55) (sT 4 1 14 (bx 12) (bx 16))))) (sT 3 2 13 (sT 2 3 16 (sT 0 1 5 (bx 18) (bx 23)) .empty) (sT 3 3 19 (sT 2 2 11 (sT 4 1 14 (bx 27) (bx 23)) .empty) (sT 1 2 11 (sT 6 1 15 (bx 55) .empty) (sF 0 3 16 (bx 16) (bx 60)))))))))) (sF 0 2 11 (bx 0) (sF 6 1 22 (sF 1 2 11 (sT 3 2 11 (bx 21) .empty) (sF 0 4 21 (bx 59) (bx 2))) (sF 6 1 21 (sF 0 4 21 (sT 4 1 14 (bx 3) (sT 1 2 11 (bx 19) (bx 16))) (sF 0 5 26 (sT 2 3 17 (bx 31) .empty) (sT 5 1 18 (sT 0 1 5 (sT 4 1 14 (bx 2) (bx 58)) (bx 53)) (bx 6)))) (sF 0 3 16 (sF 5 1 16 (bx 16) (sT 6 1 19 (bx 31) (bx 6))) (sT 6 1 19 (sF 0 5 26 (sT 2 3 17 (bx 31) .empty) (sT 5 1 18 (sT 0 1 5 (sT 4 1 14 (bx 2) (bx 58)) (bx 53)) (bx 6))) (bx 6)))))))))))))
    _ (by decide +kernel)
