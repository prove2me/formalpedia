-- Prove2me | solution 1 for GlobalTheory.T.pair_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:47:55.910928+00:00
-- url     : https://prove2.me/submissions/b61511e9-768b-45ba-b787-ed3f48ae7ca9

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairEmbedding
import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_06.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairEmbeddingStatement
import Theorems.hex_8b.hex_06.Thm_GlobalTheory_CompanionTheory_EGlue_pairEmb_of_steps
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.EGlue
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CompanionTheory.EGlue.PairSlices → GlobalTheory.CompanionTheory.EGlue.PairStep₁ → GlobalTheory.CompanionTheory.EGlue.PairStep₂ → GlobalTheory.CompanionTheory.EGlue.PairEmb := by
  first | exact @GlobalTheory.CompanionTheory.EGlue.pairEmb_of_steps | exact GlobalTheory.CompanionTheory.EGlue.pairEmb_of_steps | (intros; apply GlobalTheory.CompanionTheory.EGlue.pairEmb_of_steps <;> assumption)
end _root_.GlobalTheory.T
