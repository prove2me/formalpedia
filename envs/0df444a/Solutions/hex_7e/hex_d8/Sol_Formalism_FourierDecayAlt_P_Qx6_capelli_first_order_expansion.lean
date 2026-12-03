-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.capelli_first_order_expansion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:10:30.938248+00:00
-- url     : https://prove2.me/submissions/da5135b7-c758-4e56-af07-856258ffeddc

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_b4.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx6_pOp_cbi
import Theorems.hex_03.hex_c8.Thm_Formalism_FourierDecayAlt_P_Qx6_pOp_const
import Theorems.hex_05.hex_6b.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_aCbi
import Theorems.hex_de.hex_13.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_aY
import Theorems.hex_da.hex_69.Thm_Formalism_FourierDecayAlt_P_Qx6_capelli_block00_eq_full_minor
import Theorems.hex_4a.hex_2e.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_uC_succ
import Theorems.hex_6c.hex_b5.Thm_Formalism_FourierDecayAlt_P_Qx6_signed_sum_mulB_mB_eq_neg_tt_zero_one
import Theorems.hex_28.hex_30.Thm_Formalism_FourierDecayAlt_P_Qx6_signed_expansion_last_row_entry10
import Theorems.hex_62.hex_0f.Thm_Formalism_FourierDecayAlt_P_Qx6_capelli_minor_two_removed_eq
import Theorems.hex_53.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_P_comm
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {l : Fin r} {D : Set (Mx k r)}
  (hD : IsOpen D) (z z' : Fin (2 * r + k + 1) → ℂ) (Y : ℂ)
local notation "ho" => ho1 l hD
local notation "tt" => tB E l.succ (ho1 l hD) z z' Y
local notation "Ci" => mulB E l.succ (ho1 l hD) (aCi k l)
local notation "Cbi" => mulB E l.succ (ho1 l hD) (aCbi k l)
local notation "uu" => uC k r l.castSucc Y
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution : capelliDetFirstFactorOrder E l hD z z' uu =
    bTee E l hD uu * tt 0 0 * bTss E l hD (uu - (mdim k r l.succ : ℂ) - 1) + bTee E l hD uu * Cbi * tt 1 0 +
      Ci * tt 0 1 * bTss E l hD (uu - (mdim k r l.succ : ℂ) - 1) + Ci * Cbi * tt 1 1 := by
  have h1 := signed_expansion_last_row_entry10 (E := E) hD z z' Y (bTee E l hD uu * Cbi) 1
  have h2 := signed_sum_mulB_mB_eq_neg_tt_zero_one (E := E) hD z z' Y Ci (bTss E l hD (uu - (mdim k r l.succ : ℂ) - 1))
  have h3 : ∀ x, Cbi * mulB E l.succ ho (aY z l.succ x) * bTee E l hD uu =
      bTee E l hD uu * Cbi * mulB E l.succ ho (aY z l.succ x) := fun x => by
    rw [mul_assoc (bTee E l hD uu)]
    exact ((stp_P_comm hD (sf_aCbi l) (fun c hc _ => pOp_cbi l hc) uu).mul_left
      (stp_P_comm hD (sf_aY z x) (fun c _ _ => pOp_const l _ c) uu)).eq
  simp only [mul_one] at h1
  unfold capelliDetFirstFactorOrder scaledRowVectorOperator scaledColumnVectorOperator
  simp only [h3]
  rw [h1, h2, capelli_minor_two_removed_eq, capelli_block00_eq_full_minor, stp_uC_succ, sub_neg_eq_add, sub_neg_eq_add, sub_neg_eq_add]
end Formalism.FourierDecayAlt.P.Qx6
