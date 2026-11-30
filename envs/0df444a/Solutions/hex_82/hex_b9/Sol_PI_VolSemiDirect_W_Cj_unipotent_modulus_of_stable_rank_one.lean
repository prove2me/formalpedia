-- Prove2me | solution 1 for PI.VolSemiDirect.W.Cj.unipotent_modulus_of_stable_rank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:34:41.844851+00:00
-- url     : https://prove2.me/submissions/f222fab9-3b9b-40fe-b0e5-1356481ac826

import Mathlib
import Definitions.hex_04.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_BVRApply
import Definitions.hex_1a.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_GlGeneratedTransvectionsDiag
import Definitions.hex_85.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_UniHaar
import Definitions.hex_85.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_TraceGramNondegenerate
import Definitions.hex_ea.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_HasStableRangeOne
import Definitions.hex_90.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_OrthogonalInvarianceOfStableRankOne
import Theorems.hex_48.hex_df.Thm_PI_VolSemiDirect_W_Cj_orthogonal_invariance_of_stable_rank_one
import Theorems.hex_27.hex_68.Thm_PI_VolSemiDirect_W_Cj_trace_basis_holds
import Theorems.hex_27.hex_9b.Thm_PI_VolSemiDirect_W_Cj_trace_gram_nondegenerate
import Theorems.hex_1c.hex_11.Thm_PI_VolSemiDirect_W_Cj_vMod_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.VolSemiDirect PI.VolSemiDirect.W PI.VolSemiDirect.W.Cj
namespace PI.VolSemiDirect.W.Cj
theorem _root_.solution (h1 : AdeleStableRankOne) : VMod :=
  vMod_of (orthogonal_invariance_of_stable_rank_one h1) trace_basis_holds trace_gram_nondegenerate
end PI.VolSemiDirect.W.Cj
