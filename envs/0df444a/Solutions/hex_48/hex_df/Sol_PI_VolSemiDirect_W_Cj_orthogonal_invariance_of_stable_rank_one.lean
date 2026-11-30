-- Prove2me | solution 1 for PI.VolSemiDirect.W.Cj.orthogonal_invariance_of_stable_rank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:20:53.153693+00:00
-- url     : https://prove2.me/submissions/e36b8b82-fe96-4792-a08e-8fdf9b833def

import Mathlib
import Definitions.hex_04.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_BVRApply
import Definitions.hex_1a.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_GlGeneratedTransvectionsDiag
import Definitions.hex_85.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_UniHaar
import Definitions.hex_85.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_TraceGramNondegenerate
import Definitions.hex_ea.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_HasStableRangeOne
import Definitions.hex_90.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_OrthogonalInvarianceOfStableRankOne
import Theorems.hex_9a.hex_ea.Thm_PI_VolSemiDirect_W_Cj_gl_generated_transvections_diag
import Theorems.hex_3a.hex_ae.Thm_PI_VolSemiDirect_W_Cj_orthInv_of
import Theorems.hex_4f.hex_54.Thm_PI_VolSemiDirect_W_Cj_transvection_preserves_haar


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
theorem _root_.solution (h1 : AdeleStableRankOne) : OrthInv :=
  orthInv_of h1 gl_generated_transvections_diag transvection_preserves_haar
end PI.VolSemiDirect.W.Cj
