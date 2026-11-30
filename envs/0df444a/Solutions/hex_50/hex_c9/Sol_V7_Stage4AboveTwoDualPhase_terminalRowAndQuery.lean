-- Prove2me | solution 1 for V7.Stage4AboveTwoDualPhase.terminalRowAndQuery
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:58:20.721285+00:00
-- url     : https://prove2.me/submissions/165c51cf-772b-46f2-9569-548e02812bda

import Definitions.hex_43.hex_ed.Def_V7_Proofs_Stage4AboveTwoPrimalRepair_Closure
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Definitions.hex_ce.hex_16.Def_V7_Proofs_Stage4AboveTwoDualPhase_DualEnergy
import Theorems.hex_f3.hex_32.Thm_V7_Stage4AboveTwoDualPhase_terminal_row

set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage4AboveTwoDualPhase
namespace V7.Stage4AboveTwoDualPhase
theorem _root_.solution (p : ℝ) (n : ℕ)
    (data : AboveDualPhaseData p d n)
    (hass : AboveDualPhaseAssumptions data) :
    data.r n = data.G n ∧
      QueriedAt data.trace n (data.q n) ∧
      data.G n = data.oracle.gradient (data.q n) := by
  rcases hass with
    ⟨hdyn, hconv, hcoord, hbdd, htrace, hlen, hqueried, hr0, hupdates⟩
  rcases hdyn with ⟨hn, hcoeff, hr0Dyn, hupdatesDyn⟩
  exact ⟨terminal_row n hn data.u data.dw data.alpha data.c data.b hcoeff
    data.G data.r hr0 (fun k hk ↦ (hupdates k hk).2.1),
    (hqueried n le_rfl).1, (hqueried n le_rfl).2⟩
end V7.Stage4AboveTwoDualPhase
