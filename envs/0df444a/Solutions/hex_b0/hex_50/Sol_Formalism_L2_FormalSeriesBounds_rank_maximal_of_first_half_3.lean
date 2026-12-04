-- Prove2me | solution 3 for Formalism.L2.FormalSeriesBounds.rank_maximal_of_first_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:38:27.236577+00:00
-- url     : https://prove2.me/submissions/6b4fb3f7-fc66-4a8e-9227-c15b7f47e5a1

import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_c2.hex_56.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroFirstThenZero
import Theorems.hex_d2.hex_1f.Thm_Formalism_L2_FormalSeriesBounds_first_step_second_half
import Theorems.hex_a9.hex_24.Thm_Formalism_L2_FormalSeriesBounds_rank_maximal_of_halves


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
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (hP : FirstStepFirstHalfCondition) : RankMaximalOfNondegenerate :=
  rank_maximal_of_halves hP first_step_second_half
end Formalism.L2.FormalSeriesBounds
