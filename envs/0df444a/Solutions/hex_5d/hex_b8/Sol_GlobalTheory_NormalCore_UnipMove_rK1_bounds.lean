-- Prove2me | solution 1 for GlobalTheory.NormalCore.UnipMove.rK1_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:04:53.458306+00:00
-- url     : https://prove2.me/submissions/461558b0-aca8-4728-90ce-0d750ae450f4

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_93.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRowSectionExists
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
noncomputable section
open GlobalTheory GlobalTheory.NormalCore GlobalTheory.NormalCore.UnipMove
namespace GlobalTheory.NormalCore.UnipMove
theorem _root_.solution {n d : ℕ} (i₀ : Fin n) (j₀ : Fin d) (N : ℕ) :
    ∀ i j, N ≤ baseCellRadiiAtEntry i₀ j₀ N i j ∧ baseCellRadiiAtEntry i₀ j₀ N i j ≤ N + 1 := fun i j => by
  unfold baseCellRadiiAtEntry; split_ifs <;> omega
end GlobalTheory.NormalCore.UnipMove
