-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.PtRepPf.gv_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:06:26.073736+00:00
-- url     : https://prove2.me/submissions/0832ee2e-9ebb-43d0-9aa3-8208717309d9

import Mathlib
import Definitions.hex_7b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfA
import Definitions.hex_f1.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfB
import Theorems.hex_5b.hex_2d.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_dl_top
import Theorems.hex_8d.hex_2c.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_inv_last
import Theorems.hex_16.hex_0f.Thm_Formalism_FourierDecayAlt_P_A5x2_inv_last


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
open scoped ComplexOrder
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.PtRepPf
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
variable {m : ℕ}
namespace Formalism.L2.SG.RealObj.InfCut.PtRepPf
theorem _root_.solution {r : ℕ} {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T') (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (hG : 0 < Gv T T' Z) : IsUnit Z.det ∧ T * T' * ‖Z⁻¹ (Fin.last r) (Fin.last r)‖ ^ 2 < 1 := by
  unfold Gv at hG
  rw [dl_top] at hG
  have hdet : Z.det ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hG
    nlinarith [sq_nonneg ‖Dl Z r‖, mul_pos hT hT']
  refine ⟨isUnit_iff_ne_zero.2 hdet, ?_⟩
  rw [inv_last, norm_mul, norm_inv, mul_pow, inv_pow]
  have hd : 0 < ‖Z.det‖ ^ 2 := by positivity
  rw [show T * T' * ((‖Z.det‖ ^ 2)⁻¹ * ‖Dl Z r‖ ^ 2) = (T * T' * ‖Dl Z r‖ ^ 2) / ‖Z.det‖ ^ 2 by ring]
  rw [div_lt_one hd]
  linarith
end Formalism.L2.SG.RealObj.InfCut.PtRepPf
