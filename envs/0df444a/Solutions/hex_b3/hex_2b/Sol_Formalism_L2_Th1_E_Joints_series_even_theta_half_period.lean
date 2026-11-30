-- Prove2me | solution 1 for Formalism.L2.Th1.E.Joints.series_even_theta_half_period
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:01:54.948951+00:00
-- url     : https://prove2.me/submissions/235fe5fa-7ae6-4de0-83c8-6aa2e075563c

import Definitions.hex_3a.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementX
import Definitions.hex_1c.hex_3b.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftAnalyticW
import Definitions.hex_a5.hex_99.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_VIntegral
import Definitions.hex_8e.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLogDerivativeUnique
import Definitions.hex_0a.hex_2d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ComplexMultiplicationFieldData
import Definitions.hex_e8.hex_a0.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_BaseChangeCompatible
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Definitions.hex_da.hex_2b.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SubstFirstCoboundaryThree
import Definitions.hex_d3.hex_7e.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_Joints
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_11.hex_fe.Thm_Formalism_L2_Th1_A_IsDer_map_ofNat
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_80.hex_e9.Thm_Formalism_L2_Th1_B_Map_cc_sig1S
import Theorems.hex_1d.hex_76.Thm_Formalism_L2_Th1_B_Map_map_sigma1
import Theorems.hex_aa.hex_02.Thm_Formalism_L2_Th1_B_Map_map_wOf
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_43.hex_a7.Thm_Formalism_L2_Th1_B_fExp_add
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_51.hex_58.Thm_Formalism_L2_Th1_D_Pair_cc_ps
import Theorems.hex_26.hex_80.Thm_Formalism_L2_Th1_D_Pair_ps_comp
import Theorems.hex_8c.hex_62.Thm_Formalism_L2_Th1_E_AnaSysW_lg0
import Theorems.hex_51.hex_c9.Thm_Formalism_L2_Th1_E_AnaSysW_lgS
import Theorems.hex_db.hex_3d.Thm_Formalism_L2_Th1_E_AnaSysW_px_ptW
import Theorems.hex_11.hex_55.Thm_Formalism_L2_Th1_E_AnaSys_lg0
import Theorems.hex_e9.hex_23.Thm_Formalism_L2_Th1_E_AnaSys_lgS
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_a8.hex_80.Thm_Formalism_L2_Th1_E_weierstrass_series_eq_transported
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_fc.hex_9e.Thm_Formalism_L2_Th1_F_Universal_IsU_congr
import Theorems.hex_1b.hex_e7.Thm_Formalism_L2_Th1_F_taylorTh0
import Theorems.hex_0c.hex_6c.Thm_P2M_Formalism_L2_Th1_B_Map_map_fExp__32d85cf1f169
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E Formalism.L2.Th1.E.Joints
open Formalism.L2.Th1.E
open Formalism.L2.Th1.D (phFF thetaS)
open Formalism.InvariantFactorPaths.G7 (lgF)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1
variable {l : ℕ} [Fact l.Prime] {L : PeriodPair} {ι : ℂ ≃+* ℂ_[l]} {W : WeierstrassCurve ℂ_[l]}
namespace Formalism.L2.Th1.E.Joints
theorem _root_.solution (hU : Unif l L ι W) (ω₀ : ℂ) (hω : ω₀ ∈ L.lattice) (hω2 : ω₀ / 2 ∉ L.lattice) :
    inW l ι W (F.th0 L (ω₀ / 2)) =
      B.fExp (-(B.evenSigmaLogAtTwoTorsion W (ι (F.s2 L)) (px W (ptW l L ι W (ω₀ / 2))))) := by
  have hl0 := AnaSysW.lg0 l W
  have hs := AnaSysW.lgS l W
  have he : B.e1W W (px W (ptW l L ι W (ω₀ / 2))) = ι (L.weierstrassP (ω₀ / 2)) := by
    rw [AnaSysW.px_ptW hU _ hω2]
    unfold B.e1W AnaSysW.xc
    ring
  have hk : B.kapW W (px W (ptW l L ι W (ω₀ / 2))) =
      ι (3 * L.weierstrassP (ω₀ / 2) ^ 2 - L.g₂ / 4) := by
    unfold B.kapW
    rw [he, hU.1, map_sub, map_mul, map_pow, map_div₀, map_ofNat, map_ofNat]
  unfold inW B.evenSigmaLogAtTwoTorsion B.phE
  rw [F.taylorTh0 L ω₀ hω hω2, map_mul, B.Map.map_sigma1, B.Map.map_wOf,
    B.Map.map_fExp' _ (by simp), he, hk, weierstrass_series_eq_transported l L ι W hU, PowerSeries.subst_mul hs]
  unfold B.sigma1
  have hc : ∀ a : PowerSeries ℂ_[l], constantCoeff a = 0 →
      PowerSeries.subst (A.logSer W) (B.fExp a) = B.fExp (PowerSeries.subst (A.logSer W) a) :=
    fun a ha => (D.Pair.ps_comp (τ := Unit) hl0 ha _).symm
  rw [hc _ (B.Map.cc_sig1S _ _ _), hc _ (by simp)]
  rw [← B.fExp_add (D.Pair.cc_ps hl0 (B.Map.cc_sig1S _ _ _)) (D.Pair.cc_ps hl0 (by simp))]
  congr 1
  rw [map_neg, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C, map_div₀, map_ofNat,
    ← PowerSeries.coe_substAlgHom hs, map_neg, map_mul, map_pow, PowerSeries.coe_substAlgHom hs,
    PowerSeries.subst_X hs, PowerSeries.subst_C, neg_add, neg_neg]
  rfl
end Formalism.L2.Th1.E.Joints
