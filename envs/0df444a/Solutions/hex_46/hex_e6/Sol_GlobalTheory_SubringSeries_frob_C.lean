-- Prove2me | solution 1 for GlobalTheory.SubringSeries.frob_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:19:51.760602+00:00
-- url     : https://prove2.me/submissions/770f9e1a-db0b-4dfb-a0aa-3deebc894208

import Mathlib
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_b9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogSubstExpSubOne
import Theorems.hex_3f.hex_7b.Thm_GlobalTheory_SubringSeries_frob_apply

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
variable {p : ℕ} {hp : p ≠ 0} {σ : K →+* K}
namespace GlobalTheory.SubringSeries
theorem _root_.solution (a : K) : frob p hp σ κ (C a) = C (σ a) := by
  rw [frob_apply, map_C, expand_C]
end GlobalTheory.SubringSeries
