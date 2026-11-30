-- Prove2me | solution 1 for GlobalTheory.SubringSeries.X_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:19:43.728586+00:00
-- url     : https://prove2.me/submissions/c98f9a93-a349-4ee1-a409-9827419e0b1f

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
theorem _root_.solution (k : κ) : (X k : MvPowerSeries κ K) ∈ intS A κ := by
  classical
  intro n
  rw [coeff_X]
  split_ifs
  exacts [A.one_mem, A.zero_mem]
end GlobalTheory.SubringSeries
