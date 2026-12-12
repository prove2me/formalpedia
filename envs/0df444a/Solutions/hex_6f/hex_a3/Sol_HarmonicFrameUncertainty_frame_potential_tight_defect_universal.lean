-- Prove2me | solution 1 for HarmonicFrameUncertainty.frame_potential_tight_defect_universal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:43:19.27266+00:00
-- url     : https://prove2.me/submissions/384ee2d5-e5e8-4013-89d0-b0bb1a52e04c

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT
import Theorems.hex_cb.hex_44.Thm_HarmonicFrameUncertainty_delta1_variance_defect_universal

open HarmonicFrameUncertainty

theorem solution (eigs : List Int) :
    (eigs.length : Int) * ((eigs.length : Int) * sumSq eigs) =
      (eigs.length : Int) * (sumLin eigs * sumLin eigs) +
        sumDevSq (eigs.length : Int) (sumLin eigs) eigs := by
  have h := delta1_variance_defect_universal eigs
  rw [h, Int.mul_sub]
  omega
