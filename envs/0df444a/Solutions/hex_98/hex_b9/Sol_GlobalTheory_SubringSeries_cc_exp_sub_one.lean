-- Prove2me | solution 1 for GlobalTheory.SubringSeries.cc_exp_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:01:21.533861+00:00
-- url     : https://prove2.me/submissions/9a0d5954-4bd1-410b-81dd-12b2d080e192

import Mathlib
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_b9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogSubstExpSubOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SubringSeries
open MvPowerSeries Formalism.FG.InjVAux
variable {K : Type} [Field K] {κ : Type}
variable {A : Subring K}
namespace GlobalTheory.SubringSeries
theorem _root_.solution [CharZero K] : constantCoeff (PowerSeries.exp K - 1) = 0 := by
  change PowerSeries.constantCoeff (PowerSeries.exp K - 1) = 0
  simp
end GlobalTheory.SubringSeries
