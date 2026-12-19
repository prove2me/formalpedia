-- Prove2me | solution 1 for ProperEqExtensive.CLSR.ppad_to_eol
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:04:16.147847+00:00
-- url     : https://prove2.me/submissions/e8fb1303-29d3-4ab1-b8f1-e606534fdcec

import Theorems.hex_e8.hex_38.Thm_ProperEqExtensive_CLSR_ppad_to_bvi
import Theorems.hex_69.hex_df.Thm_ProperEqExtensive_CLSR_bvi_to_eol
import Theorems.hex_72.hex_1f.Thm_ConstrSOSP_searchReduces_trans

theorem solution :
    CardinalMatching.SearchReduces
      ⟨fun _ => True, fun c y => y ∈ ProperEqExtensive.ppadProblem c⟩ QuasiStrictNE.EndOfLine :=
  ConstrSOSP.searchReduces_trans _ _ _ ProperEqExtensive.CLSR.ppad_to_bvi
    ProperEqExtensive.CLSR.bvi_to_eol
