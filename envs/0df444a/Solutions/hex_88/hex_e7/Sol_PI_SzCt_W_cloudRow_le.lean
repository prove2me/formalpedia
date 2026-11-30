-- Prove2me | solution 1 for PI.SzCt.W.cloudRow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:48:34.663124+00:00
-- url     : https://prove2.me/submissions/8f849a34-bb3d-45bc-9e4d-4a7dd0402d7c

import Definitions.hex_01.hex_89.Def_Formalism_PeriodIntegrals_SzCt
import Definitions.hex_cc.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeCount_BlockRowLe
import Theorems.hex_91.hex_53.Thm_PI_SzCt_W_nuRow_le
import Theorems.hex_ec.hex_db.Thm_PI_SzCt_W_srcPar_lt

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
theorem _root_.solution (D : D7) (u : D.what₂.Word) (j : ℕ) (τ : D.what₂.Tau) (i : ℕ) (h : i < D.R.k) :
    DV.nuRow D u j τ i ≤ (((D.hcW u τ).u ⟨i, h⟩ : ℚ) : ℝ) + DV.wSz D j τ := by
  have hk : i < D.R.N (j - 1) := by
    unfold Formalism.BasicNotions.Ranks.N
    omega
  rw [← srcPar_lt D u τ i h]
  exact nuRow_le D u j τ i hk
end PI.SzCt.W
