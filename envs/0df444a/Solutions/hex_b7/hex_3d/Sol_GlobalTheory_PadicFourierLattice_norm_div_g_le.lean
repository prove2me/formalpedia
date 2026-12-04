-- Prove2me | solution 1 for GlobalTheory.PadicFourierLattice.norm_div_g_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:41:36.657784+00:00
-- url     : https://prove2.me/submissions/902d50dd-a06b-423a-8606-d1560c31fbdd

import Mathlib
import Definitions.hex_9b.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FourierColumnIndicator
import Definitions.hex_90.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousOfInvariant
import Theorems.hex_3a.hex_4a.Thm_GlobalTheory_PadicFourierLattice_gR_pos
import Theorems.hex_cb.hex_76.Thm_GlobalTheory_PadicFourierLattice_norm_g
import Theorems.hex_1a.hex_cc.Thm_GlobalTheory_PadicFourierLattice_norm_le_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.PadicFourierLattice
open GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
variable {g : ℕ} [hg : Fact g.Prime] {n : ℕ}
namespace GlobalTheory.PadicFourierLattice
theorem _root_.solution {x : ℚ_[g]} (h : ‖x‖ < 1) : ‖x / (g : ℚ_[g])‖ ≤ 1 := by
  rw [norm_div, norm_g, div_le_one (inv_pos.2 gR_pos)]
  exact norm_le_inv h
end GlobalTheory.PadicFourierLattice
