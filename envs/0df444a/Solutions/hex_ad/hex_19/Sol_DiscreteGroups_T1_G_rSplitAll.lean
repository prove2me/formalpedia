-- Prove2me | solution 1 for DiscreteGroups.T1.G.rSplitAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T17:07:56.607482+00:00
-- url     : https://prove2.me/submissions/b0dae4f7-164e-4a5b-a1cc-b33e50fa5e7c

import Definitions.hex_98.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_DescentOfLocalGlobalInputs
import Definitions.hex_3b.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PStringStepB
import Definitions.hex_20.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PStagesB
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_32.hex_39.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_SplitAll
import Theorems.hex_18.hex_25.Thm_DiscreteGroups_T1_G_sum_one
import Theorems.hex_48.hex_81.Thm_DiscreteGroups_T1_G_twist_zero
import Theorems.hex_76.hex_36.Thm_DiscreteGroups_T1_G_hasSat_of_sigma
import Theorems.hex_10.hex_5a.Thm_DiscreteGroups_T1_G_d_eq_one
import Theorems.hex_ea.hex_b9.Thm_DiscreteGroups_T1_G_split_freq
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7f.hex_fb.Thm_Formalism_IndefR_FWT_RhoIs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_77.hex_b2.Thm_GlobalTheory_CMVal_ExpAt_unique
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_unique
import Theorems.hex_bf.hex_2a.Thm_GlobalTheory_CMVal_IsLatSum_unique
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_CMVal_IsToricSum_unique
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_2b.hex_e4.Thm_GlobalTheory_CuspRep_CG_HasSat_unique
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_42.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_unique
import Theorems.hex_82.hex_92.Thm_GlobalTheory_CuspRep_CuspidalL2GL_IsFinitePartOf_unique
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_Dec_IsFdegG_unique
import Theorems.hex_cf.hex_0b.Thm_GlobalTheory_Dec_IsOpOf_unique
import Theorems.hex_d1.hex_f7.Thm_GlobalTheory_GO_PlTie_WtEq_unique
import Theorems.hex_d2.hex_90.Thm_GlobalTheory_Grow_IsQuotIntL1_unique
import Theorems.hex_f7.hex_18.Thm_GlobalTheory_Grow_ModGrowthExp_mono
import Theorems.hex_b9.hex_18.Thm_GlobalTheory_HeckeGal_IsLAdicOf_unique
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_b7.hex_4c.Thm_GlobalTheory_IdemModTwo_SplitAt_unique
import Theorems.hex_4f.hex_41.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FactorSeriesSupport_IsPowLabel_unique
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_2f.hex_b9.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LabelSettingScalars_IsLValue_unique
import Theorems.hex_ea.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LabelSettingScalars_IsUpTop_unique
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_a3.hex_2c.Thm_GlobalTheory_LFun_HasSatGL_unique
import Theorems.hex_f6.hex_57.Thm_GlobalTheory_LFun_IsCont_unique
import Theorems.hex_25.hex_08.Thm_GlobalTheory_LFun_IsSatVecGL_unique
import Theorems.hex_a1.hex_9e.Thm_GlobalTheory_LGrp_HasGJValue_unique
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_LGrp_HasGJ_unique
import Theorems.hex_52.hex_17.Thm_GlobalTheory_LocGL_IsCosocle_unique
import Theorems.hex_1d.hex_75.Thm_GlobalTheory_LocGL_IsLSeg_unique
import Theorems.hex_0c.hex_4f.Thm_GlobalTheory_LocGL_IsSocle_unique
import Theorems.hex_ac.hex_e8.Thm_GlobalTheory_LocGL_IsZSeg_unique
import Theorems.hex_5d.hex_03.Thm_GlobalTheory_LocLanglands_HasExponent_unique
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_7e.hex_6b.Thm_GlobalTheory_LvT_Shared_refl
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_MemLoc_CrisUnique_unique
import Theorems.hex_c6.hex_ba.Thm_GlobalTheory_OneRep_Repr_unique
import Theorems.hex_fe.hex_08.Thm_GlobalTheory_Orb_IsCharFn_unique
import Theorems.hex_8b.hex_6c.Thm_GlobalTheory_Orb_IsQuotMeasure_unique
import Theorems.hex_3e.hex_4a.Thm_GlobalTheory_Pst_IsInduced_unique
import Theorems.hex_54.hex_7e.Thm_GlobalTheory_Pst_IsModel_unique
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_RestrMeas_IsHaarProd_unique
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_ad.hex_8d.Thm_GlobalTheory_RowPar_Spec_Sub_refl
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c6.hex_7a.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_unique
import Theorems.hex_4e.hex_57.Thm_GlobalTheory_WeilM_IsTilde_unique
import Theorems.hex_b2.hex_6e.Thm_GroundTheory_Automorphic_Spherical_Bdd_mono
import Theorems.hex_20.hex_87.Thm_GroundTheory_Automorphic_Spherical_DomLE_refl
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_3d.hex_41.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_refl
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_41.hex_73.Thm_PositivityTheory_Rg_Rs_InductionInStages_isAbsPow_absC
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.Rg.Rs
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.Desc
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace DiscreteGroups.T1.G
theorem _root_.solution : RSplitAll := by
  intro hC hS hStr E _ _ _ n hn π hu ht D hD hL
  choose a d P ha hd hPu hPn hP using hStr E n D hD
  have hAsc : ∀ i, AscEmb (D.V i) (P i) (d i) := fun i => hP i (P i) (Setoid.refl (α := CuspSub E (a i)) (P i))
  have hSt : ∀ i, ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, ∃ b : Fin (d i) → Multiset ℂˣ,
      (∀ k, (CG.mk ((P i).twist (GlobalTheory.CuspRep.Model.absC E ((spehExp (d i) k : ℝ) : ℂ)))).HasSat w (b k)) ∧
        GlobalTheory.LGrp.IsSpherical (D.σ i w).ρ (GlobalTheory.LFun.KGL w (D.N i)) ∧ GlobalTheory.LFun.HasSatGL w (D.σ i w).ρ (∑ k, b k) :=
    fun i => hS E (D.N i) (a i) (d i) (D.V i) (P i) (D.σ i) (D.pos i) (D.discrete i) (hPu i) (hPn i) (hAsc i)
      (D.loc i) (fun k => GlobalTheory.CuspRep.Model.absC E ((spehExp (d i) k : ℝ) : ℂ))
      (fun k => PositivityTheory.Rg.Rs.InductionInStages.isAbsPow_absC _)
  have hAll := Filter.eventually_all.2 hSt
  have hF := split_freq hC hn (CG.mk π) hu ht
  have hd1 : ∀ i, d i = 1 := by
    intro i
    obtain ⟨w, hw, ⟨b, hb, -, hbs⟩, hl, ⟨B0, hB0, hB0n⟩⟩ := (hF.and_eventually ((hSt i).and (hL.and ht))).exists
    obtain ⟨B, ⟨b', hb', hsum⟩, hB⟩ := hl hw
    have e1 : b' i = ∑ k, b k := (hb' i).2.unique hbs
    have e2 : B0 = B := hB0.unique hB
    refine d_eq_one (P i) (ha i) (hd i) w b hb fun k z hz => hB0n z ?_
    rw [e2, ← hsum]
    exact Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, by rw [e1]; exact Multiset.mem_sum.2 ⟨k, Finset.mem_univ _, hz⟩⟩
  let k0 : ∀ i, Fin (d i) := fun i => ⟨0, by rw [hd1 i]; exact Nat.one_pos⟩
  have hsp : ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, IsSplitAt w →
      ∃ b : Fin D.c → Multiset ℂˣ, (∀ j, (CG.mk (P j)).HasSat w (b j)) ∧ (CG.mk π).HasSat w (∑ j, b j) := by
    refine (hAll.and hL).mono fun w hw hs => ?_
    obtain ⟨hst, hl⟩ := hw
    choose b hb _ hbs using hst
    obtain ⟨B, ⟨b', hb', hsum⟩, hB⟩ := hl hs
    have e : ∀ i, b' i = b i (k0 i) := fun i => ((hb' i).2.unique (hbs i)).trans (sum_one (hd1 i) (b i) (k0 i))
    refine ⟨fun i => b i (k0 i), fun i => ?_, ?_⟩
    · have h1 := hb i (k0 i)
      rwa [twist_zero (hd1 i) (k0 i) (P i)] at h1
    · have h2 : ∑ i, b i (k0 i) = B := by
        rw [← hsum]
        exact Finset.sum_congr rfl fun i _ => (e i).symm
      rw [h2]
      exact hB
  obtain ⟨j, hj⟩ := hC E n hn (CG.mk π) hu ht (Fin D.c) a (fun i => CG.mk (P i)) ha
    (fun i => (CG.isUnitary_mk _).2 (hPu i)) hsp
  have haj : a j = n := congrArg Sigma.fst hj
  have hN : ∀ i, D.N i = a i := fun i => by
    obtain ⟨h, -⟩ := hAsc i
    rw [← h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hd1 i, one_mul]
  have hone : ∀ i, i = j := by
    intro i
    by_contra hij
    have h2 : D.N i + D.N j ≤ ∑ k, D.N k := by
      rw [← Finset.sum_pair hij]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have := D.pos i
    rw [D.h, hN j, haj] at h2
    omega
  refine hAll.mono fun w hst => ?_
  choose b hb hsph hbs using hst
  refine ⟨b j (k0 j), ⟨fun i => b i (k0 i), fun i => ⟨hsph i, ?_⟩, ?_⟩, ?_⟩
  · show GlobalTheory.LFun.HasSatGL w (D.σ i w).ρ (b i (k0 i))
    rw [← sum_one (hd1 i) (b i) (k0 i)]
    exact hbs i
  · exact Fintype.sum_eq_single j fun i hi => absurd (hone i) hi
  · have h1 := hb j (k0 j)
    rw [twist_zero (hd1 j) (k0 j) (P j)] at h1
    exact hasSat_of_sigma hj h1
end DiscreteGroups.T1.G
