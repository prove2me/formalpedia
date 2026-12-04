-- Prove2me | solution 1 for Formalism.IndefR.Fock.Der.int_sesq_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:14:48.070945+00:00
-- url     : https://prove2.me/submissions/c98c1092-0b5a-476c-a030-0d190b35b62a

import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_QuadraticOperatorPureTensor
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2d.hex_5a.Thm_Formalism_IndefR_Fock_CCR_aMinusAll_eq
import Theorems.hex_38.hex_c9.Thm_Formalism_IndefR_Fock_CCR_aPlusAll_eq
import Theorems.hex_20.hex_f9.Thm_Formalism_IndefR_Fock_Norm_conj_inv_ofReal
import Theorems.hex_42.hex_99.Thm_Formalism_IndefR_Fock_Skew_dRhoSkew_of
import Theorems.hex_f1.hex_1e.Thm_Formalism_IndefR_Fock_Skew_thetaIntO
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Der
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Fock.Alg Formalism.IndefR.Fock.CCR
variable {m n : ℕ}
open Classical
namespace Formalism.IndefR.Fock.Der
theorem _root_.solution (hT : ThetaDRho D) (hL : DRhoLin D) (hC : DRhoComm D) (hLine : LineAtExists D)
    {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D} {sS sT BS BT} {pS pT : D.what₂.Tau → ℕ}
    (hP : PairSetup ψ θ S T sS sT BS BT pS pT) {μ : Measure (WO S T)} {𝓕 : Set (WO S T)}
    (hcov : IsCovolOne (ratL T S) μ 𝓕) :
    IsSesq {F | IsThetaFunO ψ S T F} (ipF μ 𝓕) ∧
    (∀ k F G, IsThetaFunO ψ S T F → IsThetaFunO ψ S T G →
      ipF μ 𝓕 (aPlusAll (heisO ψ S T) θ (fun τ => cplxO (sS τ) (sT τ)) BS BT k F) G =
        ipF μ 𝓕 F (aMinusAll (heisO ψ S T) θ (fun τ => cplxO (sS τ) (sT τ)) BS BT k G)) ∧
    (∀ k F G, IsThetaFunO ψ S T F → IsThetaFunO ψ S T G →
      ipF μ 𝓕 F (aPlusAll (heisO ψ S T) θ (fun τ => cplxO (sS τ) (sT τ)) BS BT k G) =
        ipF μ 𝓕 (aMinusAll (heisO ψ S T) θ (fun τ => cplxO (sS τ) (sT τ)) BS BT k F) G) := by
  have hstd := hP.std
  have hinf := hP.inf
  have hd : ∀ τ z F, IsThetaFunO ψ S T F → IsThetaFunO ψ S T (dRho (heisO ψ S T) θ τ z F) :=
    fun τ z F hF => (hT ψ θ hstd hinf hLine S T τ z F hF).1
  have hI := Formalism.IndefR.Fock.Skew.thetaIntO D ψ hstd S T μ 𝓕 hcov
  have hskew := Formalism.IndefR.Fock.Skew.dRhoSkew_of D hT
  have lin1 : ∀ F G H (a b : ℂ), IsThetaFunO ψ S T F → IsThetaFunO ψ S T G → IsThetaFunO ψ S T H →
      ipF μ 𝓕 (a • F + b • G) H = a * ipF μ 𝓕 F H + b * ipF μ 𝓕 G H := by
    intro F G H a b hF hG hH
    simp only [ipF, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have e : (fun w => (a * F w + b * G w) * starRingEnd ℂ (H w)) =
        fun w => a * (F w * starRingEnd ℂ (H w)) + b * (G w * starRingEnd ℂ (H w)) := by
      funext w; ring
    rw [e, integral_add ((hI F H hF hH).const_mul a) ((hI G H hG hH).const_mul b), integral_const_mul,
      integral_const_mul]
  have lin2 : ∀ F G H (a b : ℂ), IsThetaFunO ψ S T F → IsThetaFunO ψ S T G → IsThetaFunO ψ S T H →
      ipF μ 𝓕 H (a • F + b • G) = starRingEnd ℂ a * ipF μ 𝓕 H F + starRingEnd ℂ b * ipF μ 𝓕 H G := by
    intro F G H a b hF hG hH
    simp only [ipF, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have e : (fun w => H w * starRingEnd ℂ (a * F w + b * G w)) =
        fun w => starRingEnd ℂ a * (H w * starRingEnd ℂ (F w)) + starRingEnd ℂ b * (H w * starRingEnd ℂ (G w)) := by
      funext w; simp only [map_add, map_mul]; ring
    rw [e, integral_add ((hI H F hH hF).const_mul _) ((hI H G hH hG).const_mul _), integral_const_mul,
      integral_const_mul]
  have skew : ∀ τ z F G, IsThetaFunO ψ S T F → IsThetaFunO ψ S T G →
      ipF μ 𝓕 (dRho (heisO ψ S T) θ τ z F) G = -ipF μ 𝓕 F (dRho (heisO ψ S T) θ τ z G) :=
    fun τ z F G hF hG => hskew ψ θ hstd hinf hLine S T τ z μ 𝓕 hcov F G hF hG
  refine ⟨fun F G H c hF hG hH => ⟨by simpa using lin1 F G H 1 c hF hG hH, by simpa using lin2 F G H 1 c hF hG hH⟩,
    fun k F G hF hG => ?_, fun k F G hF hG => ?_⟩
  · rw [aMinusAll_eq, aPlusAll_eq, lin1 _ _ _ _ _ (hd _ _ F hF) (hd _ _ F hF) hG,
      lin2 _ _ _ _ _ (hd _ _ G hG) (hd _ _ G hG) hF, skew _ _ _ _ hF hG, skew _ _ _ _ hF hG]
    simp only [map_mul, map_neg, Formalism.IndefR.Fock.Norm.conj_inv_ofReal, Complex.conj_I]
    ring
  · rw [aMinusAll_eq, aPlusAll_eq, lin1 _ _ _ _ _ (hd _ _ F hF) (hd _ _ F hF) hG,
      lin2 _ _ _ _ _ (hd _ _ G hG) (hd _ _ G hG) hF, skew _ _ _ _ hF hG, skew _ _ _ _ hF hG]
    simp only [map_mul, map_neg, Formalism.IndefR.Fock.Norm.conj_inv_ofReal, Complex.conj_I]
    ring
end Formalism.IndefR.Fock.Der
