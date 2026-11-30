-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.RankLink.rank_link_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:59:21.372153+00:00
-- url     : https://prove2.me/submissions/16597ab3-e744-4871-a5dd-6a4066acecc1

import Definitions.hex_88.hex_a1.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondRankCount
import Definitions.hex_a3.hex_f5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GeneratorBoundOfHypotheses
import Definitions.hex_ea.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_RankLinkProof
import Theorems.hex_1e.hex_de.Thm_Formalism_MainNotions_N_Ln34_RankLink_rank_link_of_model
import Theorems.hex_81.hex_70.Thm_Formalism_MainNotions_N_Ln34_GenPf_isDVR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.RankLink
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
set_option maxHeartbeats 1000000
namespace Formalism.MainNotions.N.Ln34.RankLink
theorem _root_.solution : Formalism.MainNotions.N.Ln34.SecondPropositionOfRank := by
  intro D HW hM hR l _ hl K LL hG π' E hp T h' hh hC hJ c
  haveI := Formalism.MainNotions.N.Ln34.GenPf.isDVR (D.loc l) LL
  exact rank_link_of_model _ T _ π' _ h' c (hM l hl K LL hG π' E hp h' hh T hC hJ c)
    (hR l hl K LL hG π' E hp T h' hh hC hJ c)
end Formalism.MainNotions.N.Ln34.RankLink
