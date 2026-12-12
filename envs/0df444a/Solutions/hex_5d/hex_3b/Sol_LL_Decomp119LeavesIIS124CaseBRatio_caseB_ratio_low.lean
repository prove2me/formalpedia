-- Prove2me | solution 1 for LL_Decomp119LeavesIIS124CaseBRatio.caseB_ratio_low
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T00:03:40.033479+00:00
-- url     : https://prove2.me/submissions/2b28f64a-f61a-47b0-90e2-59a21f1d01b4

import Mathlib
import Definitions.hex_9f.hex_f4.Def_LL_Decomp119LeavesIIS124CaseBRatio_U
import Definitions.hex_25.hex_38.Def_LL_Decomp119LeavesIIS124CaseBRatio_V
import Definitions.hex_76.hex_0e.Def_LL_Decomp119LeavesIIS124CaseBRatio_frakF
import Definitions.hex_6b.hex_a1.Def_LL_Decomp119LeavesIIS124CaseBRatio_caseBDisplay
import Theorems.hex_95.hex_8b.Thm_LL_Decomp119LeavesIIS124CaseBRatio_caseB_ratio

theorem solution (x : ℝ) (hx : 2.16e20 ≤ x) (hx1 : x ≤ 1e25) :
    LL_Decomp119LeavesIIS124CaseBRatio.caseBDisplay x ≤
      0.24956 * x ^ ((5 : ℝ) / 6) * Real.log x ^ ((3 : ℝ) / 2) :=
  LL_Decomp119LeavesIIS124CaseBRatio.caseB_ratio x hx
