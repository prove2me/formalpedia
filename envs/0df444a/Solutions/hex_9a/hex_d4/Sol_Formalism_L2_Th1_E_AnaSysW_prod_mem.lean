-- Prove2me | solution 1 for Formalism.L2.Th1.E.AnaSysW.prod_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:48:42.035642+00:00
-- url     : https://prove2.me/submissions/09041515-33a3-4932-8f2c-6ef9729fd2c2

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_11.hex_27.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftPtsInt
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Theorems.hex_43.hex_40.Thm_Formalism_L2_Th1_E_AnaSysW_lg_ne
import Theorems.hex_db.hex_b1.Thm_Formalism_L2_Th1_E_AnaSysW_inW_congr
import Theorems.hex_0a.hex_47.Thm_Formalism_L2_Th1_E_AnaSysW_Rd_mul
import Theorems.hex_c3.hex_db.Thm_Formalism_L2_Th1_E_AnaSysW_Rd_add
import Theorems.hex_8f.hex_43.Thm_Formalism_L2_Th1_E_AnaSysW_Rd_const
import Theorems.hex_3a.hex_93.Thm_Formalism_L2_Th1_E_AnaSysW_Rd_id
import Theorems.hex_01.hex_13.Thm_Formalism_L2_Th1_E_AnaSysW_cc_gW
import Theorems.hex_db.hex_3d.Thm_Formalism_L2_Th1_E_AnaSysW_px_ptW
import Theorems.hex_2a.hex_4e.Thm_Formalism_L2_Th1_E_AnaSysW_scaled_x_model_point_lattice
import Theorems.hex_9a.hex_d8.Thm_Formalism_L2_Th1_E_AnaSysW_wpInW
import Theorems.hex_48.hex_f9.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_add
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_e6.hex_18.Thm_Formalism_FG_InvIntVAux_Low_add
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_b6.hex_48.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_add
import Theorems.hex_2c.hex_7d.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_const
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_28.hex_3b.Thm_Formalism_L2_Th1_E_AnaSys_Rd_add
import Theorems.hex_5e.hex_0b.Thm_Formalism_L2_Th1_E_AnaSys_Rd_const
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_22.hex_83.Thm_Formalism_L2_Th1_E_AnaSys_lg_ne
import Theorems.hex_bf.hex_8d.Thm_Formalism_L2_Th1_E_AnaSys_opU_zero_eq
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_f2.hex_51.Thm_Formalism_L2_Th1_F_TaylorWp_T_add
import Theorems.hex_2a.hex_97.Thm_Formalism_L2_Th1_F_TaylorWp_T_const
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_97.hex_8b.Thm_Formalism_L2_Th1_F_translateProduct
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_68.hex_8a.Thm_Formalism_LT_InvIntP_Low_add
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.E.AnaSysW
open Formalism.L2.Th1
variable (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l]) (W : WeierstrassCurve ℂ_[l])
variable {l ι W}
variable (l ι W)
variable {l L ι W}
variable (l L ι W)
variable {l L ι W}
variable (l L ι W)
variable {l L ι W}
namespace Formalism.L2.Th1.E.AnaSysW
theorem _root_.solution (hU : Unif l L ι W) (P Q : ℂ) (hQ : Q ∉ L.lattice) (hP : P ∈ L.lattice) :
    X ^ 2 * (gW l L ι W (P + Q) * gW l L ι W (P - Q)) =
      C (constantCoeff (gW l L ι W Q) ^ 2) *
        (C (px W (ptW l L ι W Q)) * X ^ 2 - x2 W (ptW l L ι W P)) * gW l L ι W P ^ 2 := by
  have hev : (fun z => (z * z) *
        (F.opU L (P + Q) (F.sgStar L) z * F.opU L (P - Q) (F.sgStar L) z)) =ᶠ[nhds 0]
      fun z => F.opU L Q (F.sgStar L) 0 ^ 2 *
          (L.weierstrassP Q * (z * z) + (-1) * (1 + (z * z) * L.weierstrassPExcept 0 z)) *
        (F.opU L P (F.sgStar L) z * F.opU L P (F.sgStar L) z) := by
    filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0] with z hz
    by_cases h0 : z = 0
    · subst h0
      rw [AnaSys.opU_zero_eq L P hP]
      ring
    · have hzL : z ∉ L.lattice := fun h => hz ⟨h, h0⟩
      have hzP : z + P ∉ L.lattice := fun h => hzL (by simpa using L.lattice.sub_mem h hP)
      rw [F.translateProduct L P Q z hQ hzP, L.weierstrassP_add_coe z ⟨P, hP⟩,
        ← L.weierstrassPExcept_add (0 : L.lattice) z]
      simp only [ZeroMemClass.coe_zero, sub_zero]
      field_simp
      ring
  have hz2 : Rd l ι W (fun z => z * z) _ := (Rd.id l ι W).mul (Rd.id l ι W)
  have hex : Rd l ι W (L.weierstrassPExcept 0) (inW l ι W (L.weierstrassPExcept 0)) :=
    ⟨L.analyticAt_weierstrassPExcept 0, rfl⟩
  have hl := (hz2.mul ((Rd.opU l L ι W (P + Q)).mul (Rd.opU l L ι W (P - Q)))).2
  have hr := (((Rd.const l ι W (F.opU L Q (F.sgStar L) 0 ^ 2)).mul
    (((Rd.const l ι W (L.weierstrassP Q)).mul hz2).add
      ((Rd.const l ι W (-1)).mul ((Rd.const l ι W 1).add (hz2.mul hex))))).mul
    ((Rd.opU l L ι W P).mul (Rd.opU l L ι W P))).2
  have key := hl.symm.trans ((inW_congr l ι W hev).trans hr)
  simp only [map_pow, map_neg, map_one] at key
  have hw := wpInW hU
  rw [cc_gW, px_ptW hU Q hQ, scaled_x_model_point_lattice l L ι W P hP]
  unfold gW
  simp only [map_pow, xc, map_sub]
  apply mul_left_cancel₀ (pow_ne_zero 2 (lg_ne l W))
  linear_combination (X ^ 2 * B.fExp (phW l L ι W) ^ 2) * key -
    (C (ι (F.opU L Q (F.sgStar L) 0)) ^ 2 * B.fExp (phW l L ι W) ^ 2 *
      inW l ι W (F.opU L P (F.sgStar L)) ^ 2) * hw
end Formalism.L2.Th1.E.AnaSysW
