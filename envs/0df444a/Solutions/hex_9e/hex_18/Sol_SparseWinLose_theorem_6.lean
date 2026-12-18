-- Prove2me | solution 1 for SparseWinLose.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:28:32.883517+00:00
-- url     : https://prove2.me/submissions/81382f63-620c-419a-890e-9c946b9a210c

import Mathlib
import Definitions.hex_5d.hex_08.Def_CEPolytopeHard_PPADHard
import Definitions.hex_ec.hex_24.Def_SparseWinLose_SearchProblems
import Theorems.hex_70.hex_87.Thm_ContiguousCake597_Approximate_eol_reduces_threshold
import Theorems.hex_72.hex_1f.Thm_ConstrSOSP_searchReduces_trans
import Theorems.hex_8b.hex_04.Thm_SparseWinLose_threshold_reduces_rebimatrix
import Theorems.hex_df.hex_90.Thm_SparseWinLose_rebimatrix_reduces_wsne

set_option autoImplicit false

theorem solution : ∃ c : ℕ, CEPolytopeHard.PPADHard (SparseWinLose.SparseWinLoseWSNE c) := by
  obtain ⟨c, hc⟩ := SparseWinLose.rebimatrix_reduces_wsne 240 (by norm_num)
  refine ⟨c, fun Q hQ => ?_⟩
  have h1 := ContiguousCake597.Approximate.eol_reduces_threshold
  have h2 := SparseWinLose.threshold_reduces_rebimatrix
  have h2' : CardinalMatching.SearchReduces (HZTractability.ThresholdDeg2 (1 / 12))
      (SparseWinLose.ReBimatrix (fun m => 1 / (((240 : ℕ) : ℝ) * m))) := by
    simpa using h2
  exact ConstrSOSP.searchReduces_trans _ _ _ hQ.2
    (ConstrSOSP.searchReduces_trans _ _ _ h1
      (ConstrSOSP.searchReduces_trans _ _ _ h2' hc))
