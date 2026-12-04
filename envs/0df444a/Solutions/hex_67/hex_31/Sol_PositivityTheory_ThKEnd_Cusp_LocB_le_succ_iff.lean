-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.LocB.le_succ_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:06:38.670064+00:00
-- url     : https://prove2.me/submissions/f75e1f97-0907-4111-ace8-de90894207ae

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_31.hex_61.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LeSuccIff
import Theorems.hex_8d.hex_24.Thm_PositivityTheory_ThKEnd_Cusp_LocB_u_pos
import Theorems.hex_cb.hex_23.Thm_PositivityTheory_ThKEnd_Cusp_LocB_le_mul_iff
import Theorems.hex_41.hex_d5.Thm_PositivityTheory_ThKEnd_Cusp_LocB_le_one_iff
import Theorems.hex_53.hex_4d.Thm_PositivityTheory_ThKEnd_Cusp_LocB_val_zpow
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp PositivityTheory.ThKEnd.Cusp.LocB
open ValuativeRel GlobalTheory.WeilM GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ} {ϖ : kˣ}
namespace PositivityTheory.ThKEnd.Cusp.LocB
theorem _root_.solution (h : IsUnif ϖ) {e : ℤ} {x : k} : Le ϖ (e + 1) x ↔ Le ϖ e x ∧ valuation k x ≠ valuation k (ϖ : k) ^ e := by
  have h0 : (ϖ : k) ^ e ≠ 0 := zpow_ne_zero _ ϖ.ne_zero
  have hx : x = x / (ϖ : k) ^ e * (ϖ : k) ^ e := (div_mul_cancel₀ _ h0).symm
  have hp := zpow_pos (u_pos ϖ) e
  rw [hx, add_comm, le_mul_iff (val_zpow e), le_one_iff h]
  unfold Le
  rw [← lt_iff_le_and_ne, map_mul, val_zpow]
  exact (mul_lt_iff_lt_one_left hp).symm
end PositivityTheory.ThKEnd.Cusp.LocB
