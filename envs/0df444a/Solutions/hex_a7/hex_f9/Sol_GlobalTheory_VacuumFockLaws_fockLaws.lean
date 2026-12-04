-- Prove2me | solution 1 for GlobalTheory.VacuumFockLaws.fockLaws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:46:47.93707+00:00
-- url     : https://prove2.me/submissions/2fd5bb92-9d90-4f37-b780-6fd09d4541c8

import Mathlib
import Definitions.hex_34.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_VacuumFockVectors
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
import Definitions.hex_0b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSquareIntegrable
import Definitions.hex_44.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorOInjective
import Definitions.hex_c8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumFockOfThetaSquareIntegrable
import Theorems.hex_02.hex_ca.Thm_GlobalTheory_VacuumFockLaws_fock_of_ccr
import Theorems.hex_e1.hex_d9.Thm_GlobalTheory_VacuumFockLaws_uSgn_cases
import Theorems.hex_70.hex_de.Thm_GlobalTheory_VacuumFockLaws_cplxO_uMap
import Theorems.hex_8d.hex_f6.Thm_GlobalTheory_VacuumFockLaws_commScalar_uMap
import Theorems.hex_ae.hex_26.Thm_GlobalTheory_VacuumFockLaws_fockScale_sq
import Theorems.hex_0a.hex_46.Thm_GlobalTheory_VacuumFockLaws_fockScale_ne
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_33.hex_a2.Thm_GlobalTheory_FockIndep_dRho_add
import Theorems.hex_7f.hex_29.Thm_GlobalTheory_FockIndep_dRho_smul
import Theorems.hex_b1.hex_65.Thm_GlobalTheory_FockVecInj_ccr_of_comm
import Theorems.hex_68.hex_a2.Thm_GlobalTheory_FockVecInj_injective_of_canonicalCommutation
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_04.hex_9f.Thm_GlobalTheory_OrientedRealForm_realPlace_imaginaryGenerator_re_eq_zero
import Theorems.hex_48.hex_39.Thm_GlobalTheory_RealSymplForm_realPlace_imaginaryGenerator_re_eq_zero
import Theorems.hex_47.hex_c7.Thm_GlobalTheory_Size_dRho_add
import Theorems.hex_3d.hex_6f.Thm_GlobalTheory_Size_dRho_smul
import Theorems.hex_f0.hex_28.Thm_GlobalTheory_Size_ipO_add_left
import Theorems.hex_94.hex_57.Thm_GlobalTheory_Size_ipO_add_right
import Theorems.hex_47.hex_37.Thm_GlobalTheory_Size_ipO_smul_left
import Theorems.hex_39.hex_31.Thm_GlobalTheory_Size_ipO_smul_right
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix Complex
open GlobalTheory.Chain GlobalTheory.IndefiniteRowSideFullHecke.VacuumFockVectors GlobalTheory.IndefiniteRowSideFullHecke.HermitianSymplecticScalars
open GlobalTheory.Ker (ipO)
open scoped Classical ComplexConjugate
open GlobalTheory GlobalTheory.VacuumFockLaws
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V W : HSp D} {S S' : D.what₂.Tau → SPar}
namespace GlobalTheory.VacuumFockLaws
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ)
    (hsk : DerSkew ψ θ V W) (hco : DerComm ψ θ V W) (M : DSModel V S) (M' : DSModel W S') {f : WO V W → ℂ}
    (hf : IsVacVec ψ θ M M' f) : FockLaws ψ θ M M' f := by
  classical
  have hdR_th : ∀ τ z (g : thetaSub V W ψ), IsThetaFunO ψ V W (Formalism.IndefR.Datum.dRho (heisO ψ V W) θ τ z g) :=
    fun τ z g => (hsk τ z).2.1 _ g.2
  obtain ⟨Dop, hDop⟩ : ∃ Dop : D.what₂.Tau × Matrix (Fin W.rank) (Fin V.rank) ℂ → Module.End ℂ (thetaSub V W ψ),
      ∀ p g, (Dop p g : WO V W → ℂ) = Formalism.IndefR.Datum.dRho (heisO ψ V W) θ p.1 p.2 g :=
    ⟨fun p =>
      { toFun := fun g => ⟨_, hdR_th p.1 p.2 g⟩
        map_add' := fun g g' => Subtype.ext (GlobalTheory.Size.dRho_add hψ hθ p.1 p.2 g.2 g'.2)
        map_smul' := fun c g => Subtype.ext (GlobalTheory.Size.dRho_smul p.1 p.2 c g) }, fun _ _ => rfl⟩
  have hDc : ∀ p q g, Dop p (Dop q g) = Dop q (Dop p g) + commScalar V W p.1 q.1 p.2 q.2 • g := by
    intro p q g
    apply Subtype.ext
    have h := (hco p.1 q.1 p.2 q.2).2 g g.2
    simp only [Submodule.coe_add, Submodule.coe_smul, hDop]
    rw [← h]
    abel
  obtain ⟨a, ha⟩ : ∃ a : FVar D W.rank V.rank → Module.End ℂ (thetaSub V W ψ), ∀ k, a k =
      ((fockScale D k.1 : ℂ)⁻¹) • (Dop (k.1, (1 : ℂ) • uMap M M' k) -
        I • Dop (k.1, (I * (uSgn M M' k : ℂ)) • uMap M M' k)) := ⟨_, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : FVar D W.rank V.rank → Module.End ℂ (thetaSub V W ψ), ∀ k, b k =
      (-((fockScale D k.1 : ℂ)⁻¹)) • (Dop (k.1, (1 : ℂ) • uMap M M' k) +
        I • Dop (k.1, (I * (uSgn M M' k : ℂ)) • uMap M M' k)) := ⟨_, fun _ => rfl⟩
  have hA : ∀ k (g : thetaSub V W ψ), GlobalTheory.IndefiniteRowSideFullHecke.VacuumFockVectors.creOp ψ θ M M' k g = (a k g : WO V W → ℂ) := by
    intro k g
    rw [ha]
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, Submodule.coe_smul, Submodule.coe_sub, hDop, one_smul]
    rw [← cplxO_uMap]
    rfl
  have hB : ∀ k (g : thetaSub V W ψ), GlobalTheory.IndefiniteRowSideFullHecke.VacuumFockVectors.annOp ψ θ M M' k g = (b k g : WO V W → ℂ) := by
    intro k g
    rw [hb]
    simp only [LinearMap.smul_apply, LinearMap.add_apply, Submodule.coe_smul, Submodule.coe_add, hDop, one_smul]
    rw [← cplxO_uMap]
    rfl
  have hfb : ∀ k, b k ⟨f, hf.theta⟩ = 0 := by
    intro k
    apply Subtype.ext
    rw [← hB]
    have h := hf.vac k.1 (uMap M M' k)
    unfold annih at h
    show GlobalTheory.IndefiniteRowSideFullHecke.VacuumFockVectors.annOp ψ θ M M' k f = 0
    unfold GlobalTheory.IndefiniteRowSideFullHecke.VacuumFockVectors.annOp annih
    rw [show unitMap (onb M k.1) (onb M' k.1) k.2.1 k.2.2 = uMap M M' k from rfl, h, smul_zero]
  have S1 : ∀ i j : FVar D W.rank V.rank, (fockScale D i.1 : ℂ)⁻¹ * (fockScale D j.1 : ℂ)⁻¹ *
      (commScalar V W i.1 j.1 ((1 : ℂ) • uMap M M' i) ((1 : ℂ) • uMap M M' j) -
        commScalar V W i.1 j.1 ((I * (uSgn M M' i : ℂ)) • uMap M M' i) ((I * (uSgn M M' j : ℂ)) • uMap M M' j) -
        I * (commScalar V W i.1 j.1 ((1 : ℂ) • uMap M M' i) ((I * (uSgn M M' j : ℂ)) • uMap M M' j) +
          commScalar V W i.1 j.1 ((I * (uSgn M M' i : ℂ)) • uMap M M' i) ((1 : ℂ) • uMap M M' j))) = 0 := by
    intro i j
    simp only [commScalar_uMap]
    by_cases hij : i = j
    · subst hij
      obtain ⟨y, hy⟩ : ∃ y : ℝ, tauE D i.1 D.host.xi0 = (y : ℂ) * I := by
        refine ⟨(tauE D i.1 D.host.xi0).im, ?_⟩
        apply Complex.ext <;> simp [GlobalTheory.OrientedRealForm.realPlace_imaginaryGenerator_re_eq_zero i.1]
      simp only [if_true, hy]
      rcases uSgn_cases M M' i with hs | hs <;> rw [hs] <;> simp
    · simp [hij]
  have S2 : ∀ i j : FVar D W.rank V.rank, -(fockScale D i.1 : ℂ)⁻¹ * ((fockScale D j.1 : ℂ)⁻¹ *
      (commScalar V W i.1 j.1 ((1 : ℂ) • uMap M M' i) ((1 : ℂ) • uMap M M' j) +
        commScalar V W i.1 j.1 ((I * (uSgn M M' i : ℂ)) • uMap M M' i) ((I * (uSgn M M' j : ℂ)) • uMap M M' j) +
        I * (commScalar V W i.1 j.1 ((I * (uSgn M M' i : ℂ)) • uMap M M' i) ((1 : ℂ) • uMap M M' j) -
          commScalar V W i.1 j.1 ((1 : ℂ) • uMap M M' i) ((I * (uSgn M M' j : ℂ)) • uMap M M' j)))) =
      if i = j then 1 else 0 := by
    intro i j
    simp only [commScalar_uMap]
    by_cases hij : i = j
    · subst hij
      obtain ⟨y, hy⟩ : ∃ y : ℝ, tauE D i.1 D.host.xi0 = (y : ℂ) * I := by
        refine ⟨(tauE D i.1 D.host.xi0).im, ?_⟩
        apply Complex.ext <;> simp [GlobalTheory.OrientedRealForm.realPlace_imaginaryGenerator_re_eq_zero i.1]
      have hF := fockScale_sq (D := D) i.1
      have hF0 := fockScale_ne (D := D) i.1
      rw [hy] at hF
      simp only [if_true, hy]
      rcases uSgn_cases M M' i with hs | hs <;> rw [hs] <;> clear * - hF hF0 <;> simp at hF ⊢ <;> field_simp <;>
        linear_combination (-1 : ℂ) * hF + (-8 * (Real.pi : ℂ) * (y : ℂ)) * Complex.I_sq
    · simp [hij]
  have haa : ∀ i j g, a i (a j g) = a j (a i g) := by
    intro i j g
    have h1 := (GlobalTheory.FockVecInj.ccr_of_comm Dop (fun p q => commScalar V W p.1 q.1 p.2 q.2) hDc
      (i.1, (1 : ℂ) • uMap M M' i) (i.1, (I * (uSgn M M' i : ℂ)) • uMap M M' i)
      (j.1, (1 : ℂ) • uMap M M' j) (j.1, (I * (uSgn M M' j : ℂ)) • uMap M M' j)
      ((fockScale D i.1 : ℂ)⁻¹) ((fockScale D j.1 : ℂ)⁻¹) g).1
    simp only [S1 i j, zero_smul, add_zero] at h1
    rw [ha i, ha j]
    exact h1
  have hba : ∀ i j g, b i (a j g) = a j (b i g) + (if i = j then (1 : ℂ) else 0) • g := by
    intro i j g
    have h2 := (GlobalTheory.FockVecInj.ccr_of_comm Dop (fun p q => commScalar V W p.1 q.1 p.2 q.2) hDc
      (i.1, (1 : ℂ) • uMap M M' i) (i.1, (I * (uSgn M M' i : ℂ)) • uMap M M' i)
      (j.1, (1 : ℂ) • uMap M M' j) (j.1, (I * (uSgn M M' j : ℂ)) • uMap M M' j)
      1 ((fockScale D j.1 : ℂ)⁻¹) g).2
    rw [hb i, ha j]
    simp only [LinearMap.smul_apply] at h2 ⊢
    rw [h2, map_smul, ← S2 i j]
    module
  have hmain := fock_of_ccr (thetaSub V W ψ) (fun k => GlobalTheory.IndefiniteRowSideFullHecke.VacuumFockVectors.creOp ψ θ M M' k) a b hA haa
    (fun i j g => by convert hba i j g)
    ⟨f, hf.theta⟩ hfb
  have hpt : ∀ P, ptOf ψ θ M M' f P = pureTensorL (fun k => GlobalTheory.IndefiniteRowSideFullHecke.VacuumFockVectors.creOp ψ θ M M' k) f P := fun _ => rfl
  refine ⟨fun P => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpt]
    exact hmain.1 P
  · intro l l' g hg
    rw [hA l' ⟨g, hg⟩, hA l, hA l ⟨g, hg⟩, hA l', haa]
  · intro l l' g hg
    rw [hA l' ⟨g, hg⟩, hB l, hB l ⟨g, hg⟩, hA l', hba, Submodule.coe_add, add_sub_cancel_left, Submodule.coe_smul]
    split_ifs <;> simp
  · intro μ 𝓕 hμ h𝓕 α β
    have hadd : ∀ x y z : thetaSub V W ψ, ipO μ 𝓕 ((x : WO V W → ℂ) + y) z = ipO μ 𝓕 x z + ipO μ 𝓕 y z :=
      fun x y z => GlobalTheory.Size.ipO_add_left hψ hμ h𝓕 x.2 y.2 z.2
    have hsm : ∀ (c : ℂ) (x z : WO V W → ℂ), ipO μ 𝓕 (c • x) z = c * ipO μ 𝓕 x z :=
      fun c x z => GlobalTheory.Size.ipO_smul_left μ 𝓕 c x z
    have hz : ∀ x : WO V W → ℂ, ipO μ 𝓕 x 0 = 0 := by
      intro x
      have h := GlobalTheory.Size.ipO_smul_right μ 𝓕 0 x 0
      rwa [zero_smul, map_zero, zero_mul] at h
    have hskw : ∀ p (x y : thetaSub V W ψ), ipO μ 𝓕 (Dop p x : WO V W → ℂ) y = -ipO μ 𝓕 x (Dop p y) := by
      intro p x y
      rw [hDop, hDop]
      exact (hsk p.1 p.2).2.2 μ 𝓕 hμ h𝓕 x y x.2 y.2
    have hsplit : ∀ (c c' : ℂ) (p q : D.what₂.Tau × Matrix (Fin W.rank) (Fin V.rank) ℂ) (x y : thetaSub V W ψ),
        ipO μ 𝓕 ((c • Dop p x + c' • Dop q x : thetaSub V W ψ) : WO V W → ℂ) y =
          c * ipO μ 𝓕 x (Dop p y) * (-1) + c' * ipO μ 𝓕 x (Dop q y) * (-1) := by
      intro c c' p q x y
      rw [Submodule.coe_add, hadd, Submodule.coe_smul, Submodule.coe_smul, hsm, hsm, hskw, hskw]
      ring
    have hsplit' : ∀ (c c' : ℂ) (p q : D.what₂.Tau × Matrix (Fin W.rank) (Fin V.rank) ℂ) (x y : thetaSub V W ψ),
        ipO μ 𝓕 (x : WO V W → ℂ) ((c • Dop p y + c' • Dop q y : thetaSub V W ψ) : WO V W → ℂ) =
          conj c * ipO μ 𝓕 x (Dop p y) + conj c' * ipO μ 𝓕 x (Dop q y) := by
      intro c c' p q x y
      rw [Submodule.coe_add, GlobalTheory.Size.ipO_add_right hψ hμ h𝓕 x.2 (c • Dop p y).2 (c' • Dop q y).2,
        Submodule.coe_smul, Submodule.coe_smul, GlobalTheory.Size.ipO_smul_right, GlobalTheory.Size.ipO_smul_right]
    have hcr : ∀ (k : FVar D W.rank V.rank) (x : thetaSub V W ψ), a k x = ((fockScale D k.1 : ℂ)⁻¹) • Dop (k.1, (1 : ℂ) • uMap M M' k) x +
        (-((fockScale D k.1 : ℂ)⁻¹ * I)) • Dop (k.1, (I * (uSgn M M' k : ℂ)) • uMap M M' k) x := by
      intro k x
      rw [ha]
      simp only [LinearMap.smul_apply, LinearMap.sub_apply]
      module
    have han : ∀ (k : FVar D W.rank V.rank) (x : thetaSub V W ψ), b k x = (-((fockScale D k.1 : ℂ)⁻¹)) • Dop (k.1, (1 : ℂ) • uMap M M' k) x +
        (-((fockScale D k.1 : ℂ)⁻¹ * I)) • Dop (k.1, (I * (uSgn M M' k : ℂ)) • uMap M M' k) x := by
      intro k x
      rw [hb]
      simp only [LinearMap.smul_apply, LinearMap.add_apply]
      module
    have hcj : ∀ k : FVar D W.rank V.rank, conj ((fockScale D k.1 : ℂ)⁻¹) = (fockScale D k.1 : ℂ)⁻¹ := by
      intro k
      rw [map_inv₀, Complex.conj_ofReal]
    have hadj1 : ∀ k (x y : thetaSub V W ψ), ipO μ 𝓕 (a k x : WO V W → ℂ) y = ipO μ 𝓕 x (b k y) := by
      intro k x y
      rw [hcr, han, hsplit, hsplit']
      simp only [map_neg, map_mul, hcj, Complex.conj_I]
      ring
    have hadj2 : ∀ k (x y : thetaSub V W ψ), ipO μ 𝓕 (x : WO V W → ℂ) (a k y) = ipO μ 𝓕 (b k x) y := by
      intro k x y
      rw [hcr, han, hsplit, hsplit']
      simp only [map_neg, map_mul, hcj, Complex.conj_I]
      ring
    rw [hpt, hpt, hmain.2 (ipO μ 𝓕) hadd hsm hz hadj1 hadj2 β (MvPolynomial.monomial α 1),
      MvPolynomial.coeff_monomial]
    by_cases h : α = β
    · subst h
      simp
    · simp [h]
  · have hinj := GlobalTheory.FockVecInj.injective_of_canonicalCommutation (thetaSub V W ψ) (fun k => GlobalTheory.IndefiniteRowSideFullHecke.VacuumFockVectors.creOp ψ θ M M' k) a b
      (fun _ => (1 : ℂ)) hA haa (fun i j g => by convert hba i j g) (fun _ => one_ne_zero) ⟨f, hf.theta⟩ hfb
      (fun h => hf.ne (congrArg Subtype.val h))
    intro P Q hPQ
    exact hinj hPQ
end GlobalTheory.VacuumFockLaws
