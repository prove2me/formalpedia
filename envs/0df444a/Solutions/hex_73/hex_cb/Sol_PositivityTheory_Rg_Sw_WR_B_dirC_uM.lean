-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.WR.B.dirC_uM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T12:39:18.106954+00:00
-- url     : https://prove2.me/submissions/26faac82-fa49-4c04-9658-a591d342e803

import Definitions.hex_44.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_ClsBoundA
import Definitions.hex_9a.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_ClsBoundB
import Theorems.hex_8f.hex_5e.Thm_PositivityTheory_Rg_Sw_WR_B_entry_mul_single_mul
import Theorems.hex_7b.hex_aa.Thm_PositivityTheory_Rg_Sw_WR_B_dirC_inv_entry
import Theorems.hex_e5.hex_d3.Thm_PositivityTheory_Rg_Sw_WR_B_contDiff_Am_entry
import Theorems.hex_95.hex_d7.Thm_PositivityTheory_Rg_Sw_WR_B_dirC_Am_entry
import Theorems.hex_1f.hex_6f.Thm_PositivityTheory_Rg_Sw_WR_B_det_Am_ne
import Theorems.hex_bd.hex_c3.Thm_PositivityTheory_Rg_Sw_WR_B_uM_eq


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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.WR PositivityTheory.Rg.Sw.WR.B
open PositivityTheory.Rg.Sw
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.WR.B
theorem _root_.solution {s : ℂ} (hs : s = 1 ∨ s = -1) (y : E n) (a b k l : Fin n) :
    dirC (fun y => uM s y a b) (vkl k l) y = Complex.I * s * (uM s y a l * uM s y k b) := by
  rw [show (fun y => uM s y a b) = fun y => (Am s y)⁻¹ a b from rfl,
    dirC_inv_entry (contDiff_Am_entry s) (det_Am_ne hs) (vkl k l) y (-((Complex.I * s) • Matrix.single l k (1 : ℂ)))
      (fun a b => by rw [dirC_Am_entry, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]) a b]
  rw [← uM_eq, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
    entry_mul_single_mul, smul_eq_mul]
end PositivityTheory.Rg.Sw.WR.B
