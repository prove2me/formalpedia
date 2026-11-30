-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.WR.B.norm_vM_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T12:38:51.329539+00:00
-- url     : https://prove2.me/submissions/3b4173e4-da22-475c-bd23-55ca359c8f9f

import Mathlib
import Definitions.hex_1d.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_ClsBoundAlt
import Definitions.hex_44.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_ClsBoundA
import Theorems.hex_95.hex_b8.Thm_PositivityTheory_Rg_Sw_WR_B_Bm_conjTranspose
import Theorems.hex_d0.hex_57.Thm_PositivityTheory_Rg_Sw_WR_B_Am_mul_Bm
import Theorems.hex_21.hex_cb.Thm_PositivityTheory_Rg_Sw_WR_B_det_Bm_ne
import Theorems.hex_08.hex_cc.Thm_PositivityTheory_Rg_Sw_WR_B_vM_eq
import Theorems.hex_98.hex_9a.Thm_PositivityTheory_Rg_Sw_WR_B_norm_entry_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.WR PositivityTheory.Rg.Sw.WR.B
open PositivityTheory.Rg.Sw
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.WR.B
theorem _root_.solution {s : ℂ} (hs : s = 1 ∨ s = -1) (y : E n) (a b : Fin n) : ‖vM s y a b‖ ≤ 1 := by
  rw [vM_eq]
  exact norm_entry_le y (by rw [Bm_conjTranspose hs, Am_mul_Bm hs]) (det_Bm_ne hs y) a b
end PositivityTheory.Rg.Sw.WR.B
