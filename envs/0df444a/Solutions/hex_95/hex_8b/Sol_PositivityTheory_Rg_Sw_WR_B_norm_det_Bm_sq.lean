-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.WR.B.norm_det_Bm_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T12:32:53.328972+00:00
-- url     : https://prove2.me/submissions/2b6ccdf9-6a80-42b4-8eb5-06ca8339826e

import Mathlib
import Definitions.hex_1d.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_ClsBoundAlt
import Definitions.hex_44.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_ClsBoundA
import Theorems.hex_95.hex_b8.Thm_PositivityTheory_Rg_Sw_WR_B_Bm_conjTranspose
import Theorems.hex_dc.hex_40.Thm_PositivityTheory_Rg_Sw_WR_B_det_Bm_mul_det_Am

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
theorem _root_.solution {s : ℂ} (hs : s = 1 ∨ s = -1) (y : E n) : ‖(Bm s y).det‖ ^ 2 = dP y := by
  have h := det_Bm_mul_det_Am hs y
  rw [← Bm_conjTranspose hs, det_conjTranspose, mul_comm] at h
  have h2 : star (Bm s y).det * (Bm s y).det = ((‖(Bm s y).det‖ : ℂ)) ^ 2 := Complex.conj_mul' _
  rw [h2] at h
  exact_mod_cast h
end PositivityTheory.Rg.Sw.WR.B
