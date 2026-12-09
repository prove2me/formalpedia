-- Prove2me | solution 1 for GlobalTheory.T.split_place_rank_cut_of_alternative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T20:42:13.150707+00:00
-- url     : https://prove2.me/submissions/ff342ff7-a9e7-42f7-9707-b40d78b2b9df

import Mathlib
import Definitions.hex_bc.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceRankCutOfAlternative
import Definitions.hex_d4.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionEigenfunctionMaximalCompact
import Definitions.hex_e2.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceRankCutOfAlternativeStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_f1.hex_35.Thm_GlobalTheory_CompanionTheory_Jp_split_place_rank_cut_of_local_computation
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Jp
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CompanionTheory.Jp.JpCondition → GlobalTheory.CompanionTheory.Jp.SplitPlaceRankCutEigenvalue := by
  first | exact @GlobalTheory.CompanionTheory.Jp.split_place_rank_cut_of_local_computation | exact GlobalTheory.CompanionTheory.Jp.split_place_rank_cut_of_local_computation | (intros; apply GlobalTheory.CompanionTheory.Jp.split_place_rank_cut_of_local_computation <;> assumption)
end _root_.GlobalTheory.T
