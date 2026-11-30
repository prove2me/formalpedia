-- Prove2me | solution 1 for CEPolytopeHard.rubinstein_gcircuit_hard
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:51:34.404618+00:00
-- url     : https://prove2.me/submissions/b15a33f6-2b5e-489f-8a06-792ff88effc7

import Theorems.hex_72.hex_1f.Thm_ConstrSOSP_searchReduces_trans
import Theorems.hex_70.hex_87.Thm_ContiguousCake597_Approximate_eol_reduces_threshold
import Theorems.hex_ca.hex_3c.Thm_CorrelatedAuctionComplexity_Main_threshold_to_gcircuit
import Theorems.hex_57.hex_f5.Thm_CEPolytopeHard_Red_gcsearch_to_gcproblem
import Definitions.hex_5d.hex_08.Def_CEPolytopeHard_PPADHard
open CEPolytopeHard
theorem solution :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 4 ∧ PPADHard (gcircuitProblem τ 0) := by
  refine ⟨1 / 20000, by norm_num, by norm_num, ?_⟩
  intro Q hQ
  have h1 := ConstrSOSP.searchReduces_trans _ _ _ hQ.2
    ContiguousCake597.Approximate.eol_reduces_threshold
  have h2 := ConstrSOSP.searchReduces_trans _ _ _ h1
    CorrelatedAuctionComplexity.Main.threshold_to_gcircuit
  exact ConstrSOSP.searchReduces_trans _ _ _ h2 CEPolytopeHard.Red.gcsearch_to_gcproblem
