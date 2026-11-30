-- Prove2me | solution 1 for PI.SzEatI.W.stepW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:35:16.013458+00:00
-- url     : https://prove2.me/submissions/cc4f2bc3-6250-4a80-aea5-f008174e7835

import Definitions.hex_b7.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_Development
import Definitions.hex_32.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_BDivXNonneg
import Theorems.hex_7a.hex_55.Thm_PI_SzEatI_W_b_pos
import Theorems.hex_d5.hex_ac.Thm_P2M_PI_SzEatI_W_b__pos_fa57f353c755
import Theorems.hex_2d.hex_c5.Thm_P2M_PI_SzEatI_W_w___nonneg_efe6af59b9df
import Theorems.hex_2e.hex_3e.Thm_P2M_PI_SzEatI_W_w___le_b__96b7a606f600
import Theorems.hex_33.hex_e5.Thm_P2M_PI_SzEatI_W_b__div_x_le_294d043b5582
import Theorems.hex_ea.hex_f3.Thm_P2M_PI_SzEatI_W_b__div_x_nonneg_438857a66bc8
import Theorems.hex_d3.hex_02.Thm_PI_SzEatI_W_bT_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SzEatI PI.SzEatI.W
open Formalism.BasicNotions Formalism.MainNotions.G
namespace PI.SzEatI.W
theorem _root_.solution : StepW := by
  intro D L hSz hbb j hj z
  unfold SizeData₂.lifts at hj
  obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.1 hj
  unfold wPl
  have hη := L.etaSz_pos
  have hb := b_pos L
  by_cases hth : (D.eTau (tauPl D z) : D.R.GG) ∈ D.host.thickPlaces
  · have hw := L.win_thick j hj1 hjm (tauPl D z) hth
    constructor <;> linarith [hw.1, hw.2]
  by_cases htop : (D.eTau (tauPl D z) : D.R.GG) ∈ D.host.topPlaces
  · obtain ⟨t, ht, hte⟩ := Finset.mem_image.1 htop
    have hw := L.win_top j hj1 hjm (tauPl D z) ⟨t, ht⟩ hte.symm
    have hbt := bT_le L hSz ⟨t, ht⟩
    have hbt0 := L.bT_ge ⟨t, ht⟩
    have h1 := b'_div_x_le L
    have h2 := b'_div_x_nonneg L
    have h3 := (b'_pos L).le
    constructor <;> linarith [hw.1, hw.2]
  · have hthin : D.host.IsThin (D.eTau (tauPl D z) : D.R.GG) := ⟨(D.eTau (tauPl D z)).2, htop, hth⟩
    have hw := L.win_thin j hj1 hjm (tauPl D z) hthin
    have h1 := w''_nonneg L
    have h2 := w''_le_b' L
    constructor <;> linarith [hw.1, hw.2]
end PI.SzEatI.W
