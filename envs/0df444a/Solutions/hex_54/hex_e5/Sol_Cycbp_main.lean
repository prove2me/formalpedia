-- Prove2me | solution 1 for Cycbp.main
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T23:07:14.434363+00:00
-- url     : https://prove2.me/submissions/3a2907d6-c8cb-4179-a940-e9f39e081a90

import Definitions.hex_01.hex_09.Def_Cycbp_Extract
import Definitions.hex_fc.hex_47.Def_Cycbp_Far
import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC
import Theorems.hex_a8.hex_98.Thm_Cycbp_upper
import Theorems.hex_59.hex_c6.Thm_Cycbp_maxRunTime_ge

open Cycbp

/-- **The headline theorem.** For every odd `k ≥ 5` and every `n ≥ k`,
`M_{C_k}(n) = max((k+1)/2, ⌈log_{k−1}(n + k² − 4k + 2)⌉)`. No hypotheses beyond these. -/
theorem solution (k n : ℕ) (hodd : Odd k) (hk : 5 ≤ k) (hkn : k ≤ n) :
    maxRunTime k n = max ((k + 1) / 2) (r n k) := by
  have hko : k % 2 = 1 := Nat.odd_iff.mp hodd
  apply le_antisymm
  · exact Finset.sup_le fun G _ => upper hk hko G
  · exact maxRunTime_ge hk hodd hkn
