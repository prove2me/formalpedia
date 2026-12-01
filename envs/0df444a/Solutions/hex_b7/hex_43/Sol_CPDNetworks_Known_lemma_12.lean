-- Prove2me | solution 1 for CPDNetworks.Known.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:18:37.410935+00:00
-- url     : https://prove2.me/submissions/97cd16ae-7e1b-4e71-bf3e-9a9c35aaa71b

import Mathlib
import Definitions.hex_c9.hex_7b.Def_HighDimProb_RandomMatrices_matrixOpNorm
import Definitions.hex_e0.hex_3f.Def_CPDNetworks_Known_Setting
import Theorems.hex_6d.hex_69.Thm_CPDNetworks_Unknown_lemma_12

open scoped Matrix
open HighDimProb.RandomMatrices

theorem solution : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ C : ℝ, 0 < C ∧ CPDNetworks.Known.IsNoiseConst ε C :=
  CPDNetworks.Unknown.lemma_12
