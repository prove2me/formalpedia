-- Prove2me | solution 1 for NonTracialAsymmetricBsm.thm08_heatbath_pc_brackets
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:20:09.023195+00:00
-- url     : https://prove2.me/submissions/31dda9ae-59a8-4bd0-8da1-403bf87eb81d

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem solution :
    0 < heatBathPoly 3 868 1000 ∧ heatBathPoly 3 8681 10000 < 0 ∧
    0 < heatBathPoly 4 6725 10000 ∧ heatBathPoly 4 6726 10000 < 0 ∧
    0 < heatBathPoly 5 6029 10000 ∧ heatBathPoly 5 603 1000 < 0 := by
  unfold heatBathPoly
  decide
