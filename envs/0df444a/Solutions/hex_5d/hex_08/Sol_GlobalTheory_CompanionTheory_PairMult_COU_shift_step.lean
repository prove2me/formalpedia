-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairMult.COU.shift_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:49:47.452541+00:00
-- url     : https://prove2.me/submissions/09d74781-811b-440e-b490-142bb0a5f7e3

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_55.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnnEqZeroOfDegreeZero
import Definitions.hex_49.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CreAnnApply
import Definitions.hex_ae.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketLeviModuleBoundaryPart
import Definitions.hex_65.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairMultiplicityGenericUnitary
import Theorems.hex_9f.hex_22.Thm_GlobalTheory_CompanionTheory_PairMult_COU_MorQ_bd
import Theorems.hex_11.hex_f1.Thm_GlobalTheory_CompanionTheory_PairMult_COU_MorQ_evC
import Theorems.hex_9e.hex_25.Thm_GlobalTheory_CompanionTheory_PairMult_COU_MorQ_lift_ev
import Theorems.hex_e6.hex_c5.Thm_GlobalTheory_CompanionTheory_PairMult_COU_evC_facts
import Theorems.hex_0e.hex_9e.Thm_GlobalTheory_CompanionTheory_PairMult_COU_lift_bd_comm
import Theorems.hex_bf.hex_56.Thm_GlobalTheory_CompanionTheory_PairMult_COU_pair_of_inj
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_93.hex_65.Thm_GlobalTheory_CompanionTheory_PairMult_COU_bd_deg
import Theorems.hex_35.hex_99.Thm_GlobalTheory_CompanionTheory_PairMult_COU_bd_supp
import Theorems.hex_ed.hex_ef.Thm_GlobalTheory_CompanionTheory_PairMult_COU_bdq_sq
import Theorems.hex_96.hex_ed.Thm_GlobalTheory_CompanionTheory_PairMult_COU_coverQ
import Theorems.hex_81.hex_04.Thm_GlobalTheory_CompanionTheory_PairMult_COU_cq_closed
import Theorems.hex_4d.hex_7f.Thm_GlobalTheory_CompanionTheory_PairMult_COU_lift_apply
import Theorems.hex_47.hex_9f.Thm_GlobalTheory_CompanionTheory_PairMult_COU_lift_mem
import Theorems.hex_18.hex_5e.Thm_GlobalTheory_CompanionTheory_PairMult_LeviQ_cc
import Theorems.hex_77.hex_eb.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_lift_apply
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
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
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_symm_val
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_val
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.COU
open GlobalTheory.CompanionTheory.PairMult
open CompanionTheory.D.LK (Pos key)
open Formalism.REAL (GlRel)
variable {n : ℕ}
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.PairMult.COU
theorem _root_.solution (hR : LeviRel) {lev : Fin n → ℕ} (hlev : Monotone lev) {a b : FreeAlgebra ℂ (Bool × Fin n × Fin n)}
    {S : Lt n → Prop} (hS : IsSubL lev S) (hA : HypAB n lev a b S) {j : ℕ} (IH : ShiftAt n lev a b S j) :
    ShiftAt n lev a b S (j + 1) := by
  classical
  intro V _ _ E1 E2 hE x hxS hx hxb
  obtain ⟨Y, _, _, F1, F2, π, hF, hπ, h1, h2, hY⟩ := coverQ lev E1 E2 hE
  have hm : MorQ π F1 F2 E1 E2 := ⟨h1, h2⟩

  let x' : Cq n Y := fun A => if x A = 0 then 0 else Function.surjInv hπ (x A)
  have hx'π : liftq n π x' = x := by
    funext A
    by_cases h : x A = 0
    · simp [lift_apply, x', h]
    · simp [lift_apply, x', h, Function.surjInv_eq hπ]
  have hne : ∀ A, x' A ≠ 0 → x A ≠ 0 := by
    intro A hA0 h0
    exact hA0 (by simp [x', h0])
  have hx'D : DegQ (j + 1) x' := fun A h => hx A (hne A h)
  have hx'S : SuppQ S x' := fun A h => hxS A (hne A h)
  have hz0 : liftq n π (bdq F1 F2 x') = 0 := by rw [hm.bd, hx'π, hxb]

  have hk1 : ∀ a b, ∀ y ∈ LinearMap.ker π, F1 a b y ∈ LinearMap.ker π := by
    intro a b y hy
    rw [LinearMap.mem_ker] at hy ⊢
    rw [h1, hy, map_zero]
  have hk2 : ∀ a b, ∀ y ∈ LinearMap.ker π, F2 a b y ∈ LinearMap.ker π := by
    intro a b y hy
    rw [LinearMap.mem_ker] at hy ⊢
    rw [h2, hy, map_zero]
  let G1 : Fin n → Fin n → Module.End ℂ (LinearMap.ker π) := fun a b => (F1 a b).restrict (hk1 a b)
  let G2 : Fin n → Fin n → Module.End ℂ (LinearMap.ker π) := fun a b => (F2 a b).restrict (hk2 a b)
  have hι : MorQ (LinearMap.ker π).subtype G1 G2 F1 F2 := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have hinj : Function.Injective (LinearMap.ker π).subtype := Submodule.injective_subtype _
  have hG : PairRel G1 G2 := pair_of_inj hinj hι hF

  let z' : Cq n (LinearMap.ker π) := fun A => ⟨bdq F1 F2 x' A, congrFun hz0 A⟩
  have hz' : liftq n (LinearMap.ker π).subtype z' = bdq F1 F2 x' := rfl
  have hne' : ∀ A, z' A ≠ 0 → bdq F1 F2 x' A ≠ 0 := by
    intro A hA0 h0
    exact hA0 (Subtype.ext h0)
  have hzD : DegQ j z' := fun A h => bd_deg F1 F2 hx'D A (hne' A h)
  have hzS : SuppQ S z' := fun A h => bd_supp F1 F2 (cq_closed hS) hx'S A (hne' A h)
  have hzc : bdq G1 G2 z' = 0 := by
    funext A
    apply hinj
    have e := congrFun (hι.bd z') A
    rw [hz'] at e
    have e2 : bdq F1 F2 (bdq F1 F2 x') = 0 := LinearMap.congr_fun (bdq_sq hF) x'
    rw [e2] at e
    simpa [lift_apply] using e
  obtain ⟨w', hw'S, hw'D, hw'⟩ := IH (LinearMap.ker π) G1 G2 hG z' hzS hzD hzc
  have e1 : liftq n (ev2 F1 F2 a) (bdq F1 F2 x') - evB lev (c1 F1 F2) (c2 F1 F2) b (bdq F1 F2 x') =
      bdq F1 F2 (liftq n (LinearMap.ker π).subtype w') := by
    have := congrArg (liftq n (LinearMap.ker π).subtype) hw'
    rwa [map_sub, hι.lift_ev, hι.evC lev, hι.bd, hz'] at this

  let u : Cq n Y := liftq n (ev2 F1 F2 a) x' - evB lev (c1 F1 F2) (c2 F1 F2) b x' - liftq n (LinearMap.ker π).subtype w'
  have hx'U : SuppQ (inUL lev) x' := fun A h l hl => hS.1 l (hx'S A h l hl)
  obtain ⟨f1, f2, f3⟩ := evC_facts hR hlev hF b x' hx'U
  have hub : bdq F1 F2 u = 0 := by
    have cc := lift_bd_comm (hA Y F1 F2 hF).1 hx'S
    simp only [u, map_sub]
    rw [← cc, f3, e1, sub_self]
  have huD : DegQ (j + 1) u := by
    have d1 : liftq n (ev2 F1 F2 a) x' ∈ supSub Y (fun A => A.card = j + 1) := lift_mem _ hx'D
    have d2 : evB lev (c1 F1 F2) (c2 F1 F2) b x' ∈ supSub Y (fun A => A.card = j + 1) := f2 _ hx'D
    have d3 : liftq n (LinearMap.ker π).subtype w' ∈ supSub Y (fun A => A.card = j + 1) := lift_mem _ hw'D
    exact Submodule.sub_mem _ (Submodule.sub_mem _ d1 d2) d3
  have huS : SuppQ (inUL lev) u := by
    have d1 : liftq n (ev2 F1 F2 a) x' ∈ supSub Y (fun A => ∀ i ∈ A, inUL lev i) := lift_mem _ hx'U
    have d2 : evB lev (c1 F1 F2) (c2 F1 F2) b x' ∈ supSub Y (fun A => ∀ i ∈ A, inUL lev i) := f1
    have d3 : liftq n (LinearMap.ker π).subtype w' ∈ supSub Y (fun A => ∀ i ∈ A, inUL lev i) := lift_mem _ hw'S
    exact Submodule.sub_mem _ (Submodule.sub_mem _ d1 d2) d3
  obtain ⟨t, htS, htD, ht⟩ := hY j u huS huD hub
  refine ⟨liftq n π t, lift_mem π htS, lift_mem π htD, ?_⟩
  rw [← hm.bd, ht]
  have e0 : liftq n π (liftq n (LinearMap.ker π).subtype w') = 0 := by
    funext A
    exact (w' A).2
  simp only [u, map_sub, e0, sub_zero]
  rw [hm.lift_ev, hm.evC lev, hx'π]
end GlobalTheory.CompanionTheory.PairMult.COU
