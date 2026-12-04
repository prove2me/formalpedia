-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RegroupPf.frame_congruence_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:25:17.854252+00:00
-- url     : https://prove2.me/submissions/f85dec0e-d9da-4b95-aa2c-c268c927b526

import Definitions.hex_a2.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfTermCar
import Definitions.hex_ed.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AdmNPf
import Definitions.hex_40.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ParCols
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_58.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfFrameCong
import Theorems.hex_57.hex_6e.Thm_Formalism_L2_SG_Pf_RegroupPf_coef_of_inMod
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_03.hex_c0.Thm_Formalism_L2_SG_Full_Full_frameTie
import Theorems.hex_91.hex_62.Thm_Formalism_L2_SG_NormCut_InAt_K
import Theorems.hex_88.hex_12.Thm_Formalism_L2_SG_NormCut_InAt_add
import Theorems.hex_c8.hex_c8.Thm_Formalism_L2_SG_NormCut_InAt_neg
import Theorems.hex_93.hex_5c.Thm_Formalism_L2_SG_NormCut_InAt_smul
import Theorems.hex_1b.hex_10.Thm_Formalism_L2_SG_NormCut_InAt_sub
import Theorems.hex_c3.hex_8b.Thm_Formalism_L2_SG_NormCut_InAt_sum
import Theorems.hex_6e.hex_29.Thm_Formalism_L2_SG_NormCut_fixes_inv
import Theorems.hex_d7.hex_e1.Thm_Formalism_L2_SG_NormCut_fixes_mul
import Theorems.hex_5f.hex_6b.Thm_Formalism_L2_SG_NormCut_fmat_mul
import Theorems.hex_24.hex_f8.Thm_Formalism_L2_SG_NormCut_frame_Lf
import Theorems.hex_b4.hex_8f.Thm_Formalism_L2_SG_NormCut_inclE_int
import Theorems.hex_ee.hex_3d.Thm_Formalism_L2_SG_NormCut_mulVec_fsum
import Theorems.hex_7f.hex_a0.Thm_Formalism_L2_SG_NormCut_ratLink_incl
import Theorems.hex_bd.hex_c6.Thm_Formalism_L2_SG_Pf_LatDictK_ratLink_incl
import Theorems.hex_00.hex_1a.Thm_Formalism_L2_SG_Pf_unitaryCongruence_fmat_mul
import Theorems.hex_1d.hex_42.Thm_Formalism_L2_SG_Pf_unitaryCongruence_smul_mem_mL
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
import Theorems.hex_6d.hex_bc.Thm_P2M_Formalism_L2_SG_NormCut_crd_smul__43e598ed7e8d
import Theorems.hex_bc.hex_2b.Thm_P2M_Formalism_L2_SG_NormCut_crd_sub__a6f2d7922552
import Theorems.hex_5d.hex_6e.Thm_P2M_Formalism_L2_SG_NormCut_crd_sum__df02b9439d64
import Theorems.hex_3e.hex_ad.Thm_P2M_Formalism_L2_SG_NormCut_incl_smul__5d377137496d
import Theorems.hex_3c.hex_66.Thm_P2M_Formalism_L2_SG_NormCut_incl_sub__7114b119eea2
import Theorems.hex_fe.hex_9a.Thm_P2M_Formalism_L2_SG_NormCut_incl_sum__ca0ceda8aaef
import Theorems.hex_2e.hex_dc.Thm_P2M_Formalism_L2_SG_Pf_Vanish2_crd_sub__f5130096b8ba
import Theorems.hex_ad.hex_3b.Thm_P2M_Formalism_L2_SG_Pf_Vanish2_incl_smul__15d10febf6c6
import Theorems.hex_1f.hex_12.Thm_PIW_AdelClassFin_dual_dense
import Theorems.hex_25.hex_85.Thm_PI_PoincareSeriesInner_W_split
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RegroupPf
open Formalism.L2.SG.NormCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.Pf.RegroupPf
theorem _root_.solution : FrameCongC := by
  intro D X Y u u' ρ ρ' γ σ hRL hκ
  obtain ⟨hE0, -, hZ0, -, -⟩ := frame_Lf X
  have hTF : FrameTie X u u' (X.Fu u) (X.Fu u') := Formalism.L2.SG.Full.Full.frameTie u u'
  set g1 : X.B.I.Gf := ((Y.cs u).h ρ : X.B.I.Gf) * X.xu u with hg1
  set g2 : X.B.I.Gf := ((Y.cs u').h ρ' : X.B.I.Gf) * X.xu u' with hg2
  have haC : aC (Y.cs u) ρ = g1 := rfl
  rw [haC]
  set κ := kOf X u u' ((Y.cs u).h ρ : X.B.I.Gf) ((Y.cs u').h ρ' : X.B.I.Gf) γ with hκd
  have hκ' : κ = g1⁻¹ * γ.2 * g2 := rfl
  obtain ⟨hκK, hcE, hcZ, -⟩ := hκ
  have hg0 : 0 < X.B.g := by
    rw [X.g_eq]; exact Nat.mul_pos (D.host.g_prime 0).pos (D.host.g_prime 1).pos
  set e0v : Fin (D.R.rS + 1) → VA X.B.I := Fin.snoc (α := fun _ => VA X.B.I) X.e0 X.z0 with he0v
  have he0vL : ∀ a, e0v a ∈ X.B.I.Lf := fun a => by
    refine Fin.lastCases ?_ (fun i => ?_) a
    · simp only [he0v, Fin.snoc_last]; exact hZ0
    · simp only [he0v, Fin.snoc_castSucc]; exact hE0 i

  have hcol : ∀ c : Fin (D.R.rS + 1), ∃ t : Fin (D.R.rS + 1) → X.B.I.E ⊗[X.B.I.F] Af X.B.I.F,
      (∀ a, t a ∈ IntAf X.B.I.F X.B.I.E) ∧ t c = 1 ∧ (∀ a, c < a → t a = 0) ∧
      X.B.I.fmat κ *ᵥ e0v c - ∑ a, t a • e0v a ∈ mL X.B.I X.B.g := by
    intro c
    cases c using Fin.lastCases with
    | last =>
      have hZ' : InMod X.B.I X.B.g (X.e0 '' Set.univ) ((X.B.I.fmat κ - 1) *ᵥ X.z0) := by
        rw [Set.image_univ]; exact hcZ
      obtain ⟨τ, hτI, -, hτ⟩ := coef_of_inMod X.B.I X.B.g X.e0 Set.univ _ hZ'
      refine ⟨Fin.snoc (α := fun _ => X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) τ 1, fun a => ?_, ?_, fun a ha => ?_, ?_⟩
      · cases a using Fin.lastCases with
        | last => simp only [Fin.snoc_last]; exact one_mem _
        | cast j => simp only [Fin.snoc_castSucc]; exact hτI j
      · simp only [Fin.snoc_last]
      · exact absurd ha (not_lt.2 (Fin.le_last a))
      · have e : X.B.I.fmat κ *ᵥ e0v (Fin.last _) -
            ∑ a, (Fin.snoc (α := fun _ => X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) τ 1 a) • e0v a =
            (X.B.I.fmat κ - 1) *ᵥ X.z0 - ∑ j, τ j • X.e0 j := by
          simp only [Fin.sum_univ_castSucc, he0v, Fin.snoc_castSucc, Fin.snoc_last, one_smul, Matrix.sub_mulVec,
            Matrix.one_mulVec]
          abel
        rw [e]; exact hτ
    | cast b =>
      obtain ⟨τ, hτI, hτ0, hτ⟩ := coef_of_inMod X.B.I X.B.g X.e0 {j | j.1 < b.1} _ (hcE b)
      have hτb : τ b = 0 := hτ0 b (fun h => lt_irrefl (b : ℕ) h)
      refine ⟨Fin.snoc (α := fun _ => X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) (fun j => τ j + if j = b then 1 else 0) 0,
        fun a => ?_, ?_, fun a ha => ?_, ?_⟩
      · cases a using Fin.lastCases with
        | last => simp only [Fin.snoc_last]; exact zero_mem _
        | cast j =>
          simp only [Fin.snoc_castSucc]
          refine add_mem (hτI j) ?_
          split_ifs
          · exact one_mem _
          · exact zero_mem _
      · simp [Fin.snoc_castSucc, hτb]
      · cases a using Fin.lastCases with
        | last => simp only [Fin.snoc_last]
        | cast j =>
          have hbj : b < j := Fin.castSucc_lt_castSucc_iff.1 ha
          have hj : τ j = 0 := hτ0 j (fun h => lt_asymm hbj h)
          have hjb : j ≠ b := fun h => by subst h; exact lt_irrefl _ hbj
          simp only [Fin.snoc_castSucc, hj, if_neg hjb, add_zero]
      · have e : X.B.I.fmat κ *ᵥ e0v (Fin.castSucc b) -
            ∑ a, (Fin.snoc (α := fun _ => X.B.I.E ⊗[X.B.I.F] Af X.B.I.F)
              (fun j => τ j + if j = b then 1 else 0) 0 a) • e0v a =
            (X.B.I.fmat κ - 1) *ᵥ X.e0 b - ∑ j, τ j • X.e0 j := by
          simp only [Fin.sum_univ_castSucc, he0v, Fin.snoc_castSucc, Fin.snoc_last, zero_smul, add_zero, add_smul,
            Finset.sum_add_distrib, ite_smul, one_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
            Matrix.sub_mulVec, Matrix.one_mulVec]
          abel
        rw [e]; exact hτ
  choose t htI ht1 ht0 htm using hcol

  set s : D.host.E → X.B.I.E ⊗[X.B.I.F] Af X.B.I.F :=
    fun x => Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F) (X.ιE.symm x) with hs
  have happ : ∀ c a, ∃ ξ : 𝓞 D.host.E, ∃ y ∈ IntAf X.B.I.F X.B.I.E,
      t c a = s (ξ : D.host.E) + (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) * y := by
    intro c a
    obtain ⟨a', y, hy, he⟩ := PIW.AdelClassFin.dual_dense X.B.I.F X.B.I.E X.B.g hg0 (t c a) (htI c a)
    have hint : IsIntegral ℤ (X.ιE (a' : X.B.I.E)) := (a'.2 : IsIntegral ℤ (a' : X.B.I.E)).map X.ιE.toRingHom.toIntAlgHom
    refine ⟨⟨X.ιE (a' : X.B.I.E), hint⟩, y, hy, ?_⟩
    show t c a = Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F) (X.ιE.symm (X.ιE (a' : X.B.I.E))) + _
    rw [RingEquiv.symm_apply_apply]
    exact he
  choose ξ0 y0 hy0 hξ0 using happ
  set ξ : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (𝓞 D.host.E) :=
    fun a c => if a < c then ξ0 c a else if a = c then 1 else 0 with hξd
  have hsI : ∀ a c, s (ξ a c : D.host.E) ∈ IntAf X.B.I.F X.B.I.E := fun a c => inclE_int X (ξ a c)
  have hrel : ∀ a c, ∃ y ∈ IntAf X.B.I.F X.B.I.E,
      t c a = s (ξ a c : D.host.E) + (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) * y := by
    intro a c
    rcases lt_trichotomy a c with h | h | h
    · refine ⟨y0 c a, hy0 c a, ?_⟩
      simp only [hξd, if_pos h]
      exact hξ0 c a
    · subst h
      refine ⟨0, zero_mem _, ?_⟩
      simp only [hξd, lt_irrefl, if_false, if_pos rfl, ht1, mul_zero, add_zero, hs]
      simp
    · refine ⟨0, zero_mem _, ?_⟩
      have hna : ¬ a < c := not_lt.2 h.le
      have hne : a ≠ c := ne_of_gt h
      simp only [hξd, if_neg hna, if_neg hne, ht0 c a h, mul_zero, add_zero, hs]
      simp
  refine ⟨ξ, fun a b hab => ?_, fun a => ?_, fun b => ?_⟩
  · simp only [hξd, if_neg (not_lt.2 hab.le), if_neg (ne_of_gt hab)]
  · simp [hξd]

  set Yv : Fin (D.R.rS + 1) → VA X.B.I := fun a => X.B.I.fmat g1⁻¹ *ᵥ incl X.B.I (X.crd ((X.Fu u).fvec a)) with hY
  set Yv' : Fin (D.R.rS + 1) → VA X.B.I := fun c => X.B.I.fmat g2⁻¹ *ᵥ incl X.B.I (X.crd ((X.Fu u').fvec c))
    with hY'
  have fixE : ∀ (w : D.what₂.Word) (h : Formalism.L2.SG.PoincareInHH.PoincareSetting.Hfin X w) (a : Fin D.R.rS),
      X.B.I.fmat ((h : X.B.I.Gf) * X.xu w)⁻¹ *ᵥ incl X.B.I (X.crd (X.eX a)) = incl X.B.I (X.crd (X.eX a)) :=
    fun w h a => fixes_inv X (fixes_mul X (h.2 _ (Or.inl (Or.inl ⟨a, rfl⟩))) ((X.xu_fix w a).1))
  have fixZ : ∀ (w : D.what₂.Word) (h : Formalism.L2.SG.PoincareInHH.PoincareSetting.Hfin X w),
      X.B.I.fmat ((h : X.B.I.Gf) * X.xu w)⁻¹ *ᵥ incl X.B.I (X.crd (X.zu w)) =
        X.B.I.fmat (X.xu w)⁻¹ *ᵥ incl X.B.I (X.crd (X.zu w)) := by
    intro w h
    have hz : X.B.I.fmat (h : X.B.I.Gf)⁻¹ *ᵥ incl X.B.I (X.crd (X.zu w)) = incl X.B.I (X.crd (X.zu w)) :=
      fixes_inv X (h.2 _ (Or.inr rfl))
    rw [_root_.mul_inv_rev, fmat_mul, ← Matrix.mulVec_mulVec, hz]
  have hYa : ∀ a, InAt X.B.I X.B.g X.B.g (e0v a - Yv a) := by
    intro a
    refine Fin.lastCases ?_ (fun i => ?_) a
    · simp only [he0v, hY, Fin.snoc_last, FlagG.fvec, hTF.2.1, hg1, fixZ]
      have := InAt_neg X (X.xu_z u)
      rwa [neg_sub] at this
    · simp only [he0v, hY, Fin.snoc_castSucc, FlagG.fvec, hTF.1 i, hg1, fixE]
      exact (X.basisApprox i).1
  have hY'a : ∀ c, InAt X.B.I X.B.g X.B.g (e0v c - Yv' c) := by
    intro c
    refine Fin.lastCases ?_ (fun i => ?_) c
    · simp only [he0v, hY', Fin.snoc_last, FlagG.fvec, hTF.2.2.2, hg2, fixZ]
      have := InAt_neg X (X.xu_z u')
      rwa [neg_sub] at this
    · simp only [he0v, hY', Fin.snoc_castSucc, FlagG.fvec, hTF.2.2.1 i, hg2, fixE]
      exact (X.basisApprox i).1

  have e : X.B.I.fmat g1⁻¹ *ᵥ incl X.B.I (X.crd (σ (frame (lf D (X.Fu u')) b) -
      frameAct (frame (lf D (X.Fu u))) ξ b)) = X.B.I.fmat κ *ᵥ Yv' b - ∑ a, s (ξ a b : D.host.E) • Yv a := by
    simp only [frameAct, crd_sub', crd_sum', crd_smul', incl_sub', incl_sum', incl_smul', Matrix.mulVec_sub,
      mulVec_fsum, Matrix.mulVec_smul, ratLink_incl X hRL]
    congr 1
    simp only [hY', Matrix.mulVec_mulVec, hκ', ← fmat_mul]
    congr 2
    group
  rw [e]
  have split : X.B.I.fmat κ *ᵥ Yv' b - ∑ a, s (ξ a b : D.host.E) • Yv a =
      (X.B.I.fmat κ *ᵥ e0v b - ∑ a, t b a • e0v a) - X.B.I.fmat κ *ᵥ (e0v b - Yv' b) +
        ∑ a, (t b a - s (ξ a b : D.host.E)) • e0v a + ∑ a, s (ξ a b : D.host.E) • (e0v a - Yv a) := by
    simp only [Matrix.mulVec_sub, smul_sub, sub_smul, Finset.sum_sub_distrib]
    abel
  rw [split]
  have inAt_mL : ∀ w : VA X.B.I, w ∈ mL X.B.I X.B.g → InAt X.B.I X.B.g X.B.g w := fun w hw =>
    ⟨1, Nat.coprime_one_left _, by rw [Nat.cast_one, one_smul]; exact hw⟩
  refine InAt_add X (InAt_add X (InAt_sub X (inAt_mL _ (htm b)) (InAt_K X hκK (hY'a b)))
    (InAt_sum X _ _ fun a _ => inAt_mL _ ?_)) (InAt_sum X _ _ fun a _ => InAt_smul X (hsI a b) (hYa a))
  obtain ⟨y, hy, hty⟩ := hrel a b
  rw [hty, add_sub_cancel_left, mul_smul]
  have hyL : y • e0v a ∈ X.B.I.Lf := by
    have : y • e0v a = (⟨y, hy⟩ : IntAf X.B.I.F X.B.I.E) • e0v a := rfl
    rw [this]; exact Submodule.smul_mem _ _ (he0vL a)
  exact Formalism.L2.SG.Pf.unitaryCongruence.smul_mem_mL X.B.I hyL
end Formalism.L2.SG.Pf.RegroupPf
