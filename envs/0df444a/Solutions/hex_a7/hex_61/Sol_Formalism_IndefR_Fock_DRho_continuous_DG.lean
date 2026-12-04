-- Prove2me | solution 1 for Formalism.IndefR.Fock.DRho.continuous_DG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:41:17.121333+00:00
-- url     : https://prove2.me/submissions/8ba62946-d567-41ff-9491-b2a37c3b6b54

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Theorems.hex_f8.hex_96.Thm_Formalism_IndefR_Fock_DRho_finPart_Lb
import Theorems.hex_0d.hex_17.Thm_Formalism_IndefR_Fock_DRho_continuous_sigH
import Theorems.hex_c0.hex_d9.Thm_Formalism_IndefR_Fock_DRho_infPart_Lb_sigH
import Theorems.hex_ef.hex_22.Thm_Formalism_IndefR_Fock_DRho_symplOH_real_fin
import Theorems.hex_ba.hex_fe.Thm_Formalism_IndefR_Fock_DRho_contDiff_G
import Theorems.hex_44.hex_f3.Thm_Formalism_IndefR_Fock_DRho_hasFDerivAt_G
import Theorems.hex_bc.hex_41.Thm_Formalism_IndefR_Fock_DRho_cont_symplOH_right
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_c3.hex_d9.Thm_Formalism_IndefR_Fin_symplOH_add_left
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_6d.hex_e4.Thm_Formalism_L2_Col_ZSubHasBlocks_mono
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped TensorProduct ContDiff ComplexOrder ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.DRho
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ}
namespace Formalism.IndefR.Fock.DRho
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) (v : V D T.rank S.rank) :
    Continuous fun x : WO S T => fderiv ℝ (G f x) 0 v := by
  obtain ⟨U, hUo, hU⟩ := hf.level
  rw [continuous_iff_continuousAt]
  intro x0
  have : ContinuousAdd (AE D) := IsModuleTopology.toContinuousAdd (AF D.host.F) _
  let sg0 : WO S T → V D T.rank S.rank := fun x => sigH D _ _ (x - x0)
  let b : WO S T → WO S T := fun x => x + Lb D _ _ (-(sg0 x)) + -x0
  have hsc : Continuous sg0 := by
    have e : sg0 = fun x => sigH D _ _ x - sigH D _ _ x0 := funext fun x => map_sub _ _ _
    rw [e]
    exact continuous_sigH.sub continuous_const
  have hb : Continuous b := (continuous_id.add (continuous_Lb.comp hsc.neg)).add continuous_const
  have hb0 : b x0 = 0 := by simp [b, sg0]
  have hbinf : ∀ x i j, infPart D (b x i j) = 0 := by
    intro x i j
    have e : b x = x - x0 - Lb D _ _ (sigH D _ _ (x - x0)) := by
      simp only [b, sg0, map_neg]
      abel
    rw [e]
    show infPart D ((x - x0) i j - Lb D _ _ (sigH D _ _ (x - x0)) i j) = 0
    rw [(infPart D).map_sub, infPart_Lb_sigH, sub_self]
  have hψ0 : ∀ a, ψ a ≠ 0 := fun a h => by
    have := hψ.1.2.1 a
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have key : ∀ x, b x ∈ U →
      fderiv ℝ (G f x) 0 v = (ψ (symplOH S T x0 (b x)))⁻¹ * fderiv ℝ (G f x0) (sg0 x) v := by
    intro x hx
    have hGx : G f x = fun u => (ψ (symplOH S T x0 (b x)))⁻¹ * G f x0 (sg0 x + u) := by
      funext u
      have hx' : x + Lb D _ _ u = x0 + Lb D _ _ (sg0 x + u) + b x := by
        simp only [b, map_add, map_neg]
        abel
      have hl := congrFun (hU (b x) hx (by ext i j; exact hbinf x i j)) (x0 + Lb D _ _ (sg0 x + u))
      have h0 := (symplOH_real_fin S T (Lb D _ _ (sg0 x + u)) (b x) (finPart_Lb _) (hbinf x)).1
      change ψ (symplOH S T (x0 + Lb D _ _ (sg0 x + u)) (b x)) * f (x0 + Lb D _ _ (sg0 x + u) + b x) =
        f (x0 + Lb D _ _ (sg0 x + u)) at hl
      rw [Fin.symplOH_add_left, h0, add_zero] at hl
      show f (x + Lb D _ _ u) = (ψ (symplOH S T x0 (b x)))⁻¹ * f (x0 + Lb D _ _ (sg0 x + u))
      rw [hx', ← hl, ← mul_assoc, inv_mul_cancel₀ (hψ0 _), one_mul]
    rw [hGx]
    have hc : HasFDerivAt (fun u => (ψ (symplOH S T x0 (b x)))⁻¹ * G f x0 (sg0 x + u))
        ((ψ (symplOH S T x0 (b x)))⁻¹ • fderiv ℝ (G f x0) (sg0 x)) 0 := by
      have hd : HasFDerivAt (G f x0) (fderiv ℝ (G f x0) (sg0 x)) ((fun u : V D T.rank S.rank => sg0 x + u) 0) := by
        simp only [add_zero]
        exact hasFDerivAt_G hf x0 _
      have := (hd.comp (0 : V D T.rank S.rank) ((hasFDerivAt_id (0 : V D T.rank S.rank)).const_add (sg0 x))).const_mul
        (ψ (symplOH S T x0 (b x)))⁻¹
      simpa [Function.comp_def] using this
    rw [hc.fderiv]
    simp
  have hcont : Continuous fun x => (ψ (symplOH S T x0 (b x)))⁻¹ * fderiv ℝ (G f x0) (sg0 x) v := by
    refine Continuous.mul ?_ ?_
    · exact (hψ.1.1.comp ((cont_symplOH_right S T x0).comp hb)).inv₀ fun x => hψ0 _
    · exact (((contDiff_G hf x0).continuous_fderiv (by simp)).comp hsc).clm_apply continuous_const
  have hev : ∀ᶠ x in nhds x0, b x ∈ U :=
    hb.continuousAt.preimage_mem_nhds (by rw [hb0]; exact hUo.mem_nhds U.zero_mem)
  exact hcont.continuousAt.congr (hev.mono fun x hx => (key x hx).symm)
end Formalism.IndefR.Fock.DRho
