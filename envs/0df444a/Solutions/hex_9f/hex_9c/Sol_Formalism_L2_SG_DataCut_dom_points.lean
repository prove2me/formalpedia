-- Prove2me | solution 1 for Formalism.L2.SG.DataCut.dom_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:41:31.514459+00:00
-- url     : https://prove2.me/submissions/f9b691f4-99cb-444f-afed-4135d690f219

import Mathlib
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_cf.hex_bf.Def_Formalism_HermitianCurvature_StatementTC
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Definitions.hex_8b.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AddedBlockKernelSupport
import Definitions.hex_96.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DensitySumsAndDomination
import Definitions.hex_17.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportLoc
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_93.hex_2c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_CardFilterResCharLe
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Theorems.hex_ce.hex_37.Thm_Formalism_L2_SG_DataCut_density_gram_matrix_sub_posSemidef
import Theorems.hex_32.hex_e4.Thm_Formalism_L2_SG_DataCut_normalizing_weight_nonneg
import Theorems.hex_ef.hex_a4.Thm_Formalism_L2_SG_DataCut_normalizing_weight_eq_zero
import Theorems.hex_a4.hex_19.Thm_Formalism_L2_SG_DataCut_rows_pair
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_a8.hex_67.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_add
import Theorems.hex_8a.hex_08.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_MemM_add
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_c5.hex_08.Thm_Formalism_L2_SG_Pf_autR_nonneg
import Theorems.hex_27.hex_f1.Thm_Formalism_L2_SG_Pf_bbtop_mulSupport_finite
import Theorems.hex_22.hex_86.Thm_Formalism_L2_SG_Pf_ktop_sub_posSemidef
import Theorems.hex_1c.hex_56.Thm_Formalism_L2_SG_Pf_supportVec_of_normProd
import Theorems.hex_c8.hex_8d.Thm_Formalism_L2_SG_SupportG_n0_eq_of_normG_eq
import Theorems.hex_0c.hex_95.Thm_Formalism_L2_SG_TermDef_term_atPt_finite
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.ptEquiv_apply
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
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] PI.GGMirBoundW.blkM_cc
attribute [local simp] PI.GGMirBoundW.blkM_cl
attribute [local simp] PI.GGMirBoundW.blkM_lc
attribute [local simp] PI.GGMirBoundW.blkM_ll
attribute [local simp] PI.GGMirBoundW.colM_cc
attribute [local simp] PI.GGMirBoundW.colM_cl
attribute [local simp] PI.GGMirBoundW.colM_lc
attribute [local simp] PI.GGMirBoundW.colM_ll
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.DataCut
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical ValuativeRel
open scoped ComplexOrder
variable {D : Formalism.BasicNotions.D7} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
namespace Formalism.L2.SG.DataCut
theorem _root_.solution (hN : SupportG.NormProd D) {δ : ∀ p : PlF D, (D.s.atP p).Fp}
    {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} (hA : ∀ p, Agree δ M p)
    (hrows : IsRowReps D F0 what₂) {nc : ℝ} (hnc : 0 < nc) (vR : TermDef.Term D u u' F0 what₂ → ℝ)
    {κ : TermDef.Term D u u' F0 what₂ → ℕ} (hκ : RowLabel κ) (hTF : TermDef.TermsAtFinite D u u')
    (hsig : (VS D).SigOK) {θ0 : ∀ p, Option ((M p).Cls D.R.rS)}
    (hU : ∀ w : Point D.host.E (D.R.rS + 1),
      (∃ S : Finset (PlF D), Formalism.L2.SG.Pf.UnramOff M δ (D.mem u).A.T (D.mem u').A.T θ0 S w) ∧
        ∀ p, Formalism.L2.SG.Pf.BBsq M δ (D.mem u).A.T (D.mem u').A.T p w)
    {th : TermDef.Term D u u' F0 what₂ → ∀ p, Option ((M p).Cls D.R.rS)} {dn : TermDef.Term D u u' F0 what₂ → ℝ}
    (hres : ∀ γ w, EligAt γ w → Formalism.L2.SG.Pf.Restricted θ0 (th γ)) (sd : ℝ) (hsd : 0 ≤ sd)
    (hdn : ∀ γ w, EligAt γ w → dn γ ≤ sd) (hPS : PartnerSumC δ M vR th) (hFC : FiberCntC δ M vR nc th dn)
    {ι : Type} [Fintype ι] (w : ι → Point D.host.E (D.R.rS + 1)) :
    (Matrix.of fun x y => (sd : ℂ) * KtopG M δ (D.mem u).A.T (D.mem u').A.T (w x) (w y) -
      ∑' ρ, chat vR κ nc ρ (w x) * star (chat vR κ nc ρ (w y))).PosSemidef := by
  classical
  have hfinA : ∀ x, {t : TermDef.Term D u u' F0 what₂ | t.atPt (w x)}.Finite := fun x =>
    TermDef.term_atPt_finite hTF hsig F0 what₂ hrows (w x)
  let Γ : ι → Finset (TermDef.Term D u u' F0 what₂) := fun x => (hfinA x).toFinset.filter Elig
  have hΓ : ∀ x t, t ∈ Γ x ↔ EligAt t (w x) := by
    intro x t
    simp only [Γ, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq, EligAt]
    tauto
  let n : ι → ℝ := fun x => n0 nc (D.mem u).A.T (D.mem u').A.T (w x)
  have hn0 : ∀ x, 0 ≤ n x := fun x => normalizing_weight_nonneg hnc.le _ _ _
  have hnG : ∀ x, 0 < n x → Gpt (D.mem u).A.T (D.mem u').A.T (w x) ≠ 0 := by
    intro x h hG
    have : n x = 0 := normalizing_weight_eq_zero hG
    linarith
  let dat : ι → TermDef.Term D u u' F0 what₂ → Option D.host.E × (∀ p, Option ((M p).Cls D.R.rS)) :=
    fun x t => (kind (w x), th t)
  obtain ⟨Θs, hΘs⟩ : ∃ Θs : Finset (Option D.host.E × (∀ p, Option ((M p).Cls D.R.rS))),
      Θs = Finset.univ.biUnion (fun x => (Γ x).image (dat x)) := ⟨_, rfl⟩
  have maps : ∀ x, ∀ t ∈ Γ x, dat x t ∈ Θs := fun x t ht => by
    rw [hΘs]
    exact Finset.mem_biUnion.2 ⟨x, Finset.mem_univ _, Finset.mem_image_of_mem _ ht⟩
  have memΘ : ∀ j : Θs, ∃ x, ∃ t ∈ Γ x, dat x t = j.1 := by
    intro j
    have hj : j.1 ∈ Finset.univ.biUnion (fun x => (Γ x).image (dat x)) := by rw [← hΘs]; exact j.2
    obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.1 hj
    obtain ⟨t, ht, he⟩ := Finset.mem_image.1 hx
    exact ⟨x, t, ht, he⟩
  choose xr rep hrep hdat using memΘ
  have repE : ∀ j, EligAt (rep j) (w (xr j)) := fun j => (hΓ _ _).1 (hrep j)
  have e1 : ∀ j : Θs, j.1.1 = kind (w (xr j)) := fun j => (congrArg Prod.fst (hdat j)).symm
  have e2 : ∀ j : Θs, j.1.2 = th (rep j) := fun j => (congrArg Prod.snd (hdat j)).symm
  have hresΘ : ∀ j ∈ Θs, Formalism.L2.SG.Pf.Restricted θ0 j.2 := fun j hj => by
    rw [e2 ⟨j, hj⟩]
    exact hres _ _ (repE ⟨j, hj⟩)
  have hkindΘ : ∀ j ∈ Θs, ∃ x, j.1 = kind (w x) := fun j hj => ⟨xr ⟨j, hj⟩, e1 ⟨j, hj⟩⟩
  choose Sx hSx using fun x => (hU (w x)).1
  have hB : ∀ x p, Formalism.L2.SG.Pf.BBsq M δ (D.mem u).A.T (D.mem u').A.T p (w x) := fun x => (hU (w x)).2
  let v : Θs → ι → ℂ := fun j x => BBG M δ (D.mem u).A.T (D.mem u').A.T (w x) j.1.1 j.1.2
  let a : Θs → ℝ := fun j => (Formalism.L2.SG.Pf.autR M j.1.2)⁻¹
  let dens : Θs → ℝ := fun j => dn (rep j)
  have hsupp : ∀ j x y, v j x ≠ 0 → v j y ≠ 0 → n x = n y := by
    intro j x y hx hy
    exact SupportG.n0_eq_of_normG_eq (Formalism.L2.SG.Pf.supportVec_of_normProd hN δ M hA _ _ (w x) (w y) j.1.1 j.1.2
      (Formalism.L2.SG.Pf.bbtop_mulSupport_finite (hSx x) (hresΘ j.1 j.2))
      (Formalism.L2.SG.Pf.bbtop_mulSupport_finite (hSx y) (hresΘ j.1 j.2)) hx hy) _
  have hclose := density_gram_matrix_sub_posSemidef v a dens sd n (fun j => inv_nonneg.2 (Formalism.L2.SG.Pf.autR_nonneg _))
    (fun j => hdn _ _ (repE j)) hsd hn0 hsupp
  have hKA := Formalism.L2.SG.Pf.ktop_sub_posSemidef w θ0 Sx hSx hB Θs (fun j hj => ⟨hkindΘ j hj, hresΘ j hj⟩)
  have hrow : ∀ x y, ∑' ρ, chat vR κ nc ρ (w x) * star (chat vR κ nc ρ (w y)) =
      if 0 < n x ∧ 0 < n y then ((n x : ℂ) * ∑ j, (dens j : ℂ) * (a j : ℂ) * v j x * star (v j y)) /
        ((Real.sqrt (n x * n y) : ℝ) : ℂ) else 0 := by
    intro x y
    split_ifs with hxy
    · rw [rows_pair vR hκ nc hPS (w x) (w y) (Γ x) (Γ y) (hΓ x) (hΓ y) (hnG y hxy.2),
        Real.sqrt_mul (hn0 x), Complex.ofReal_mul]
      congr 1
      rw [← Finset.sum_fiberwise_of_maps_to (maps x), ← Finset.sum_coe_sort Θs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hfib : ∀ t ∈ (Γ x).filter (fun t => dat x t = j.1),
          (PairVal.massTerm t : ℂ) * PairVal.cAt vR t (w x) *
            star (BBG M δ (D.mem u).A.T (D.mem u').A.T (w y) (kind (w x)) (th t)) =
          ((PairVal.massTerm t : ℂ) * PairVal.cAt vR t (w x)) * star (v j y) := by
        intro t ht
        have h2 := (Finset.mem_filter.1 ht).2
        simp only [v, ← h2, dat]
      rw [Finset.sum_congr rfl hfib, ← Finset.sum_mul]
      have hF := hFC (w x) (hnG x hxy.1) (rep j) (w (xr j)) (repE j)
      have hset : ∀ t, (EligAt t (w x) ∧ kind (w x) = kind (w (xr j)) ∧ th t = th (rep j)) ↔
          t ∈ (Γ x).filter (fun t => dat x t = j.1) := by
        intro t
        rw [Finset.mem_filter, hΓ, ← hdat j]
        simp only [dat, Prod.mk.injEq]
        try tauto
      have hsum : ∑ t ∈ (Γ x).filter (fun t => dat x t = j.1), (PairVal.massTerm t : ℂ) * PairVal.cAt vR t (w x) =
          (n x : ℂ) * (dens j : ℂ) * (a j : ℂ) * v j x := by
        have h1 : ∑ t ∈ (Γ x).filter (fun t => dat x t = j.1), (PairVal.massTerm t : ℂ) * PairVal.cAt vR t (w x) =
            ∑' t : {t : TermDef.Term D u u' F0 what₂ // EligAt t (w x) ∧ kind (w x) = kind (w (xr j)) ∧
              th t = th (rep j)}, (PairVal.massTerm t.1 : ℂ) * PairVal.cAt vR t.1 (w x) := by
          rw [← Finset.tsum_subtype]
          exact ((Equiv.subtypeEquivRight hset).tsum_eq
            (fun t : {t // t ∈ (Γ x).filter (fun t => dat x t = j.1)} =>
              (PairVal.massTerm t.1 : ℂ) * PairVal.cAt vR t.1 (w x))).symm
        rw [h1, hF.tsum_eq]
        simp only [n, dens, a, v, e1 j, e2 j]
      rw [hsum]
      ring
    · have h0 : n x = 0 ∨ n y = 0 := by
        by_contra h
        push_neg at h
        exact hxy ⟨lt_of_le_of_ne (hn0 x) (Ne.symm h.1), lt_of_le_of_ne (hn0 y) (Ne.symm h.2)⟩
      rcases h0 with h0 | h0
      · have hc : ∀ ρ, chat vR κ nc ρ (w x) = 0 := fun ρ => by
          have h0' : n0 nc (D.mem u).A.T (D.mem u').A.T (w x) = 0 := h0
          simp only [chat, h0', Real.sqrt_zero, Complex.ofReal_zero, div_zero]
        simp [hc]
      · have hc : ∀ ρ, chat vR κ nc ρ (w y) = 0 := fun ρ => by
          have h0' : n0 nc (D.mem u).A.T (D.mem u').A.T (w y) = 0 := h0
          simp only [chat, h0', Real.sqrt_zero, Complex.ofReal_zero, div_zero]
        simp [hc]
  have hM : (Matrix.of fun x y => (sd : ℂ) * KtopG M δ (D.mem u).A.T (D.mem u').A.T (w x) (w y) -
      ∑' ρ, chat vR κ nc ρ (w x) * star (chat vR κ nc ρ (w y))) =
      (sd : ℂ) • (Matrix.of fun x y => KtopG M δ (D.mem u).A.T (D.mem u').A.T (w x) (w y) -
        ∑ j ∈ Θs, (((Formalism.L2.SG.Pf.autR M j.2)⁻¹ : ℝ) : ℂ) * BBG M δ (D.mem u).A.T (D.mem u').A.T (w x) j.1 j.2 *
          star (BBG M δ (D.mem u).A.T (D.mem u').A.T (w y) j.1 j.2)) +
      (Matrix.of fun x y => (sd : ℂ) * ∑ j, (a j : ℂ) * v j x * star (v j y) -
        (if 0 < n x ∧ 0 < n y then ((n x : ℂ) * ∑ j, (dens j : ℂ) * (a j : ℂ) * v j x * star (v j y)) /
          ((Real.sqrt (n x * n y) : ℝ) : ℂ) else 0)) := by
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [hrow x y]
    have hA' : ∑ j : Θs, (a j : ℂ) * v j x * star (v j y) = ∑ j ∈ Θs,
        (((Formalism.L2.SG.Pf.autR M j.2)⁻¹ : ℝ) : ℂ) * BBG M δ (D.mem u).A.T (D.mem u').A.T (w x) j.1 j.2 *
          star (BBG M δ (D.mem u).A.T (D.mem u').A.T (w y) j.1 j.2) :=
      Finset.sum_coe_sort Θs (fun j => (((Formalism.L2.SG.Pf.autR M j.2)⁻¹ : ℝ) : ℂ) *
        BBG M δ (D.mem u).A.T (D.mem u').A.T (w x) j.1 j.2 *
          star (BBG M δ (D.mem u).A.T (D.mem u').A.T (w y) j.1 j.2))
    rw [hA']
    ring
  rw [hM]
  exact (hKA.smul (Complex.zero_le_real.2 hsd)).add hclose
end Formalism.L2.SG.DataCut
