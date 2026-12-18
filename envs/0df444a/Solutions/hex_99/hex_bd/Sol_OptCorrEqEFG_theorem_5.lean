-- Prove2me | solution 1 for OptCorrEqEFG.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:12:15.903483+00:00
-- url     : https://prove2.me/submissions/441364f5-d837-4b01-a876-f1d9b4394228

import Theorems.hex_e1.hex_3a.Thm_OptCorrEqEFG_T5_anyNash_inFIXP
import Theorems.hex_2a.hex_27.Thm_OptCorrEqEFG_T5_basicFIXP_slReduces_anyNash
import Theorems.hex_1b.hex_fa.Thm_FixpReciprocal_SLReduces_trans

open OptCorrEqEFG FixpReciprocal

theorem solution : FixpReciprocal.FIXPComplete anyNash :=
  ⟨OptCorrEqEFG.T5.anyNash_inFIXP, fun _ hP =>
    SLReduces_trans hP OptCorrEqEFG.T5.basicFIXP_slReduces_anyNash⟩
