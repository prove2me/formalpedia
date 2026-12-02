-- Prove2me | solution 1 for PI.VolSemiDirect.W.SR.stable_rank_one_adeles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:40:07.503839+00:00
-- url     : https://prove2.me/submissions/4d85fdef-c02f-41b1-bb8a-1b5f6194888e

import Mathlib
import Definitions.hex_e3.hex_60.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_CjDefs
import Definitions.hex_ea.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_HasStableRangeOne
import Theorems.hex_9a.hex_ef.Thm_PI_VolSemiDirect_W_SR_sr1_prod
import Theorems.hex_32.hex_7a.Thm_PI_VolSemiDirect_W_SR_stable_rank_one_finite_adeles
import Theorems.hex_ce.hex_35.Thm_PI_VolSemiDirect_W_SR_stable_rank_one_infinite_adeles

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W PI.VolSemiDirect.W.SR
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped RestrictedProduct
namespace PI.VolSemiDirect.W.SR
theorem _root_.solution : Cj.AdeleStableRankOne := by
  intro F _ _
  exact sr1_prod (stable_rank_one_infinite_adeles F) (stable_rank_one_finite_adeles F)
end PI.VolSemiDirect.W.SR
