-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.rank_maximal_of_halves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:02:27.796061+00:00
-- url     : https://prove2.me/submissions/1e06d1b9-dafd-4368-9d0b-d2e458b8d423

import Definitions.hex_6b.hex_1c.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalOfNondegenerate
import Definitions.hex_f7.hex_26.Def_Formalism_LocalToGlobal_CharacterGerms_FirstStepSecondHalfCondition
import Theorems.hex_30.hex_25.Thm_Formalism_L2_FormalSeriesBounds_rank_maximal_first_step_of_halves
import Theorems.hex_e5.hex_39.Thm_Formalism_L2_FormalSeriesBounds_rank_maximal_of_nondegenerate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (hP : FirstStepFirstHalfCondition) (hQ : FirstStepSecondHalfCondition) : RankMaximalOfNondegenerate :=
  rank_maximal_of_nondegenerate (rank_maximal_first_step_of_halves hP hQ)
end Formalism.L2.FormalSeriesBounds
