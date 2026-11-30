-- Prove2me | solution 1 for GlobalTheory.Core.Rk.le_log_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:58:08.91096+00:00
-- url     : https://prove2.me/submissions/21a2e6f3-5536-40cb-ad38-ed23deaa2104

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Theorems.hex_02.hex_ad.Thm_GlobalTheory_Core_Rk_Xu_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open Formalism.BasicNotions
namespace GlobalTheory.Core.Rk
theorem _root_.solution (D : D7) (u : D.what₂.Word) :
    Real.log (D.mem u).A.Xu - 2 * Real.log (D.mem u).A.GamP / ((D.R.f : ℝ) * D.R.k) ≤ Real.log ((D.mem u).A.T : ℝ) := by
  have hG : 0 < (D.mem u).A.GamP := lt_trans one_pos (D.mem u).A.one_lt_gammaP
  have hs : 0 < (D.mem u).A.Tstar := mul_pos (Xu_pos D u) (Real.rpow_pos_of_pos hG _)
  refine le_trans (le_of_eq ?_) (Real.log_le_log hs (D.T_win u).1)
  unfold ColumnsAtT.Tstar
  rw [Real.log_mul (Xu_pos D u).ne' (Real.rpow_pos_of_pos hG _).ne', Real.log_rpow hG]
  ring
end GlobalTheory.Core.Rk
