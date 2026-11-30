-- Prove2me | solution 1 for PI.SzCt.W.nuRow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:42:04.577663+00:00
-- url     : https://prove2.me/submissions/d7281d65-74c8-455e-a153-3ab25af89623

import Definitions.hex_01.hex_89.Def_Formalism_PeriodIntegrals_SzCt
import Definitions.hex_cc.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeCount_BlockRowLe
import Theorems.hex_e2.hex_2f.Thm_PI_SzCt_W_shift_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.G
open scoped BigOperators
open PI PI.SzCt PI.SzCt.W
namespace PI.SzCt.W
theorem _root_.solution (D : D7) (u : D.what₂.Word) (j : ℕ) (τ : D.what₂.Tau) (i : ℕ)
    (hi : i < D.R.N (j - 1)) :
    DV.nuRow D u j τ i ≤ ((DV.srcPar D u τ i : ℚ) : ℝ) + DV.wSz D j τ := by
  have := shift_pos D j i hi
  unfold DV.nuRow
  linarith
end PI.SzCt.W
