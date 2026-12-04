-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.DFrameAtPf.gv_pos_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:02:02.062809+00:00
-- url     : https://prove2.me/submissions/f7f316d3-2984-46c3-a484-6a510f4a932b

import Mathlib
import Definitions.hex_15.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DFrameAtPfA
import Definitions.hex_38.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DFrameAtPfB
import Theorems.hex_7e.hex_9c.Thm_Formalism_L2_SG_Pf_Carrier_DFrameAtPf_lamS_last
import Theorems.hex_dd.hex_b9.Thm_Formalism_L2_SG_Pf_Carrier_DFrameAtPf_lamS_ne
import Theorems.hex_08.hex_d2.Thm_Formalism_L2_SG_Pf_Carrier_DFrameAtPf_zhat_famSc
import Theorems.hex_18.hex_f9.Thm_Formalism_L2_SG_Pf_Carrier_DFrameAtPf_gv_scale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.DFrameAtPf
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut.PtRepPf
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ}
namespace Formalism.L2.SG.Pf.Carrier.DFrameAtPf
theorem _root_.solution (T T' : ℝ) (e : Fin r → Fin n → ℂ) (z z' : Fin n → ℂ) (G : Matrix (Fin n) (Fin n) ℂ)
    (s0 sc : ℝ) (hsc : sc ≠ 0) (h0 : 0 < Gv T T' (Zhat ε (famSc s0 e z) (famSc s0 e z') G)) :
    0 < Gv T T' (Zhat ε (famSc sc e z) (famSc sc e z') G) := by
  rw [zhat_famSc, gv_scale T T' _ (lamS_last sc)]
  rw [zhat_famSc, gv_scale T T' _ (lamS_last s0)] at h0
  have hpos : 0 < Gv T T' (Zhat ε (fam e z) (fam e z') G) := by
    by_contra hc
    push_neg at hc
    have h5 : ‖∏ a, lamS r s0 a‖ ^ 4 * Gv T T' (Zhat ε (fam e z) (fam e z') G) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
    linarith
  have hne : ∏ a, lamS r sc a ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun a _ => lamS_ne hsc a)
  exact mul_pos (pow_pos (norm_pos_iff.mpr hne) 4) hpos
end Formalism.L2.SG.Pf.Carrier.DFrameAtPf
