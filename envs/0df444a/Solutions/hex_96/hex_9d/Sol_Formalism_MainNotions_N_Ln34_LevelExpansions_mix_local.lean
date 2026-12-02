-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.LevelExpansions.mix_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:19:18.774018+00:00
-- url     : https://prove2.me/submissions/0c8ffdaa-da09-4a33-bdc8-453e81d8cfdd

import Definitions.hex_65.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_TmulMkLMemInvLOfValAtMemFilC
import Definitions.hex_12.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_MixLocal
import Theorems.hex_90.hex_ba.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_letE_inv
import Theorems.hex_27.hex_67.Thm_Formalism_CL_CSOddG_core
import Theorems.hex_63.hex_02.Thm_Formalism_CL_CSharp_core
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_00.hex_d2.Thm_Formalism_MainNotions_LiftingTheory_liftb_q_unit__00d292
import Theorems.hex_40.hex_d7.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_filC_anti
import Theorems.hex_42.hex_bc.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_letE_mul_self
import Theorems.hex_00.hex_ce.Thm_Formalism_MainNotions_N_Ln34_DescentValuation_u3downPf_filC_low
import Theorems.hex_28.hex_8c.Thm_Formalism_MainNotions_N_Ln34_DescentValuation_u3downPf_jumps
import Theorems.hex_2d.hex_1d.Thm_Formalism_MainNotions_N_Ln34_DescentValuation_u3downPf_lev_E
import Theorems.hex_8d.hex_27.Thm_Formalism_MainNotions_N_Ln34_DescentValuation_u3downPf_map_NcS
import Theorems.hex_70.hex_84.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_Dv_transfer
import Theorems.hex_d5.hex_1a.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_Eat_mem
import Theorems.hex_42.hex_6b.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_Gd_mul
import Theorems.hex_60.hex_e1.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_Gd_unit
import Theorems.hex_af.hex_c3.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_ValH_sum
import Theorems.hex_26.hex_5c.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_algE_smul
import Theorems.hex_21.hex_d0.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_caseB
import Theorems.hex_44.hex_ad.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_caseC
import Theorems.hex_7d.hex_08.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_combine
import Theorems.hex_dd.hex_b0.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_compare
import Theorems.hex_8c.hex_bb.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_core
import Theorems.hex_fa.hex_3e.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_dv
import Theorems.hex_57.hex_78.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_fact2
import Theorems.hex_40.hex_2b.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_filC_top
import Theorems.hex_6f.hex_14.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_fildR_gap
import Theorems.hex_fe.hex_34.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_integ
import Theorems.hex_b4.hex_bf.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_letE_mem
import Theorems.hex_e4.hex_d8.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_lev_alg
import Theorems.hex_bc.hex_e9.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_lev_letE
import Theorems.hex_43.hex_a0.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_lev_smul
import Theorems.hex_8e.hex_e4.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_lifts_mono
import Theorems.hex_b3.hex_9e.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_memNL0
import Theorems.hex_8d.hex_30.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_root
import Theorems.hex_06.hex_bc.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_simple
import Theorems.hex_dd.hex_a4.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_tmul_mkL_mem_InvL_of_valAt_mem_filC
import Theorems.hex_20.hex_1e.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_van_of_dvd
import Theorems.hex_4f.hex_fe.Thm_Formalism_MainNotions_N_Ln34_ModelFPf_NL_le_LamLA
import Theorems.hex_ae.hex_51.Thm_Formalism_MainNotions_N_Ln34_ModelFPf_lev_letE
import Theorems.hex_d3.hex_19.Thm_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_map_PiNS
import Theorems.hex_60.hex_7b.Thm_Formalism_MainNotions_N_Ln34_u3upPf_lift
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fe.hex_f3.Thm_Formalism_MainNotions_UnusedSlot80_LevR_lev_letE
import Theorems.hex_98.hex_b5.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_add
import Theorems.hex_70.hex_b2.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_mul
import Theorems.hex_84.hex_4c.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_pow
import Theorems.hex_78.hex_7d.Thm_Formalism_MainNotions_WachCoordinates_Br_letE_mul_self
import Theorems.hex_8e.hex_21.Thm_Formalism_NG_QuotientPowerLengths_core
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_23.hex_1a.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyCore_core
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_33.hex_db.Thm_Formalism_WachCohomologyFacts_LaurentOrder_inj
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_7b.hex_2e.Thm_Formalism_WindowSums_AnnihilatorQuotientResidues_core
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_31.hex_6e.Thm_P2M_Formalism_MainNotions_N_Ln34_DescentValuation_u3downPf_cc____4f8eb1550dad
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_3f.hex_5b.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_SES_swap
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.LevelExpansions
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.DescentValuation TensorProduct
open Formalism.MainNotions.ElementDenominator PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Ln34.LevelExpansions
theorem _root_.solution [IsDomain O] (hinj : Function.Injective (algebraMap O LL))
    [IsAdicComplete (Ideal.span {((PD.p : ℕ) : O)}) O] [Fact PD.p.Prime]
    {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
    {Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop} {s' : ℕ} {π' : LetA O n} {E : ZMod n → Polynomial O}
    {h' M σ S η ρ yc : ℕ} {c : ZMod n} {up : (K →ₐ[Qp] LL) → Bool} {b : (K →ₐ[Qp] LL) → ℕ}
    {α : FrA W π' (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') h' M c} {β : FrB W π' (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') h' M c}
    (hp9 : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W 2 s' π' E) (hs : 2 * s' = PD.p - 1) (hs1 : 1 ≤ s')
    (hprim : ∀ τ ζ, Pt c ζ τ → IsPrimitiveRoot ζ PD.p)
    (hzO : ∀ ζ : LL, IsPrimitiveRoot ζ PD.p → ∃ z : O, algebraMap O LL z = ζ)
    (hΓ : ∀ τ ζ, Pt c ζ τ → ∃ u : LL, u ≠ 0 ∧
      ∀ a, W.lev c ζ (W.γA W.gamK a) = rescale u (W.lev c ζ a))
    (hPt : ∀ τ ζ, Pt c ζ τ → Formalism.MainNotions.DeltaInvariantLattices.OverLetter W τ c)
    (hcard : ∀ τ τ' τ'', Formalism.MainNotions.DeltaInvariantLattices.OverLetter W τ c → Formalism.MainNotions.DeltaInvariantLattices.OverLetter W τ' c →
      Formalism.MainNotions.DeltaInvariantLattices.OverLetter W τ'' c → τ ≠ τ' → τ'' = τ ∨ τ'' = τ')
    (hun : ∀ m : ℕ, ¬ PD.p ∣ m → IsUnit (m : O))
    (hc1 : IsCrys PD T₁.ρ) (hc2 : IsCrys PD T₂.ρ)
    (hd1 : ∀ τ, JumpsInV PD T₁.ρ τ (deep (up τ) (b τ) S ∪ Set.Icc (-(η : ℤ)) η))
    (hd2 : ∀ τ, JumpsInV PD T₂.ρ τ (deep (up τ) (b τ) S ∪ Set.Icc (-(η : ℤ)) η))
    (hηb : ∀ τ, η < b τ) (hbS : ∀ τ, b τ + S ≤ h') (hh : 1 ≤ h')
    (hfr : IsFrame W Pt π' (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') h' M σ c α β)
    (hMF1 : ModelF W T₁ Pt π' (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') h' M c α β)
    (hMF2 : ModelF W T₂ Pt π' (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') h' M c α β) (hM : 1 ≤ M)
    (V₁ : ValH W T₁ Pt π' c) (V₂ : ValH W T₂ Pt π' c) (hW : WKill W F ρ)
    (hNL : NinLam W T₁ (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') h') (hG1 : GamPi W T₁ π') (hG2 : GamPi W T₂ π')
    (hyc : ∀ b B : ℕ, b ≤ h' → b ≤ B + 2 * η → B ≤ b →
      b - B + 1 + 2 * padicValNat PD.p (b.choose (B - 1)) ≤ 2 * yc) :
    ThirdPropositionSlot W F Pt π' (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') h' M S up b c (ρ + max (2 * σ) yc) α := by
  intro f hf x hx hFil h1 y hy hα
  set Eπ := Formalism.MainNotions.DeltaInvariantLattices.Eat E π' with hEπ
  have hj1 := fun τ => u3downPf_jumps T₁ τ (up τ) (b τ) S η h' (hd1 τ) (hηb τ) (hbS τ)
  have hj2 := fun τ => u3downPf_jumps T₂ τ (up τ) (b τ) S η h' (hd2 τ) (hηb τ) (hbS τ)
  obtain ⟨w, hw⟩ := hp9.2.2.1
  obtain ⟨w', hw'⟩ := hp9.2.2.2.2.1
  have hπΔ : π' ∈ W.AΔ := hp9.1
  have hEΔ : Eπ ∈ W.AΔ := Eat_mem W hπΔ E
  have hπu : IsUnit (algebraMap (LetA O n) W.EE π') := by
    rw [hw, map_mul, map_pow]
    exact (w.isUnit.map _).mul (W.EE_π.pow _)
  have hEu : IsUnit (algebraMap (LetA O n) W.EE Eπ) := by
    have hq := Formalism.MainNotions.LiftingTheory.liftb_q_unit W
    rw [hw', map_mul] at hq
    exact isUnit_of_mul_isUnit_right hq
  have hE := fun τ ζ (hpt : Pt c ζ τ) => u3downPf_lev_E W c ζ (hprim τ ζ hpt) Eπ w' hw'
  have hp0 : (PD.p : O) ≠ 0 := by
    intro h
    have h2 : (PD.p : LL) = 0 := by rw [← map_natCast (algebraMap O LL), h, map_zero]
    have := W.v_l
    rw [h2, AddValuation.map_zero] at this
    exact WithTop.top_ne_coe this
  obtain ⟨g, hgU, hgD, hgI⟩ := tmul_mkL_mem_InvL_of_valAt_mem_filC W Pt π' Eπ h' S up b c hπu hEu
    (fun τ ζ hpt => u3downPf_cc_π' W c ζ (hprim τ ζ hpt) π' _ w hw) hE hΓ f hf
  have low : ∀ (T : LocLat G Qp LL O), ValH W T Pt π' c →
      (∀ τ, JumpsInV PD T.ρ τ (deep (up τ) (b τ) S ∪ Set.Icc (-(η : ℤ)) η)) →
      ∀ τ ζ, Pt c ζ τ → ∀ z ∈ NcS W T (c - 1), ∀ a : ℤ,
      (if up τ then a ≤ -(η : ℤ) else a ≤ -((b τ : ℤ) + S)) →
      valAt W T c ζ z ∈ Formalism.MainNotions.DeltaInvariantLattices.FilC (PD := PD) T τ a := by
    intro T V hd τ ζ hpt z hz a ha
    obtain ⟨k, hk⟩ := V.fil τ ζ hpt z hz
    refine u3downPf_filC_low T τ a (fun i hi => ?_) le_rfl hk
    have h := hd τ i hi
    have := hηb τ
    unfold deep at h
    split_ifs at h ha <;> simp only [Set.mem_union, Set.mem_Icc] at h <;> omega
  have hC : ∀ (T : LocLat G Qp LL O), ValH W T Pt π' c →
      (∀ τ, JumpsInV PD T.ρ τ (deep (up τ) (b τ) S ∪ Set.Icc (-(η : ℤ)) η)) →
      ∀ z (hz : z ∈ NcS W T (c - 1)), (∀ τ ζ, Pt c ζ τ → up τ = true →
        valAt W T c ζ z ∈ Formalism.MainNotions.DeltaInvariantLattices.FilC (PD := PD) T τ (b τ)) →
      f ⊗ₜ mkL W T π' c z hz ∈ InvL W T Pt π' Eπ h' c ⊤ := by
    intro T V hd z hz hU
    refine hgI T z hz fun τ ζ hpt => ?_
    have := hbS τ
    cases hu : up τ
    · exact ⟨_, hgD τ ζ hpt hu, low T V hd τ ζ hpt z hz _ (by simp only [hu]; push_cast; omega)⟩
    · refine ⟨_, hgU τ ζ hpt hu, ?_⟩
      rw [show (h' : ℤ) - ((h' - b τ : ℕ) : ℤ) = b τ by omega]
      exact hU τ ζ hpt hu
  have hxU : ∀ τ ζ, Pt c ζ τ → up τ = true →
      valAt W T₂ c ζ x ∈ Formalism.MainNotions.DeltaInvariantLattices.FilC (PD := PD) T₂ τ (b τ) :=
    fun τ ζ hpt hu => hFil τ (hPt τ ζ hpt) hu ζ hpt
  have hI2 := hC T₂ V₂ hd2 x hx hxU
  have hyI : y ∈ InvS W T₂ π' Eπ h' 1 c := hMF2.2.2.2.1 _ h1 y hy hα hI2
  have hroot : ∀ τ ζ, Pt c ζ τ → ∃ r : O, constantCoeff (W.lev c ζ π') = algebraMap O LL r ∧
      (PD.p : O) ∣ r ^ 2 := by
    intro τ ζ hpt
    obtain ⟨z, hz⟩ := hzO ζ (hprim τ ζ hpt)
    exact root W hinj hp9 hs c (hprim τ ζ hpt) hz
  obtain ⟨x₁, hx₁, hFx₁⟩ := hW (c - 1) x hx
  have hdiff : W.map F x₁ - ((PD.p : ℕ) : O) ^ ρ • x ∈ PiNS W T₂ π' 1 := by
    rw [hFx₁, sub_self]; exact Submodule.zero_mem _
  obtain ⟨a, ha, hea, hΛ, hup, hdn, -⟩ := hf
  by_cases hA : ∃ τ ζ, Pt c ζ τ ∧ up τ = false
  swap
  · refine lifts_mono W F (Nat.le_add_right _ _) (u3upPf_lift W F Pt π' Eπ h' M ρ c _ _ hMF2 hM hW hNL
      hG1 hG2 _ h1 (memNL0 W T₂ Pt π' Eπ h' c ha hea hΛ x hx fun τ ζ hpt => ?_) y hy hα)
    have hu : up τ = true := by
      by_contra hu
      exact hA ⟨τ, ζ, hpt, by simpa using hu⟩
    have := hbS τ
    refine ⟨h' - b τ, fun i hi => hup τ ζ hpt hu i (by omega), ?_⟩
    rw [show (h' : ℤ) - ((h' - b τ : ℕ) : ℤ) = b τ by omega]
    exact hxU τ ζ hpt hu
  by_cases hB : ∀ τ ζ, Pt c ζ τ → ∃ τ' ζ', Pt c ζ' τ' ∧ up τ' = false ∧
      constantCoeff (W.lev c ζ' π') = constantCoeff (W.lev c ζ π')
  · refine lifts_mono W F (Nat.le_add_right _ _) (core W F hfr hc1 hc2 hj1 hj2 hMF1 hMF2 hM f x hx x₁ hx₁
      ρ hdiff (hgI T₁ x₁ hx₁ fun τ ζ hpt => ?_) hI2 h1 y hy hα)
    cases hu : up τ
    · exact ⟨_, hgD τ ζ hpt hu, low T₁ V₁ hd1 τ ζ hpt x₁ hx₁ _ (by simp only [hu]; push_cast; omega)⟩
    · obtain ⟨τ', ζ', hpt', hu', hcc⟩ := hB τ ζ hpt
      obtain ⟨r, hr, hpr⟩ := hroot τ ζ hpt
      obtain ⟨u, hyu, -⟩ := simple W hinj hp9 c (hprim τ ζ hpt) hr
      obtain ⟨u', hyu', huu'⟩ := simple W hinj hp9 c (hprim τ' ζ' hpt') (hcc.trans hr)
      have ht := (dv W hp9 hs1 c hpr).transfer hyu' huu' hyu (h' + b τ' + S) g g 0
        (fun i hi => by rw [zero_mul]; exact hgD τ' ζ' hpt' hu' i hi)
      have := hηb τ'
      refine ⟨h' + b τ' + S, fun i hi => ?_, low T₁ V₁ hd1 τ ζ hpt x₁ hx₁ _
        (by simp only [hu]; push_cast; omega)⟩
      have h2 := ht i hi
      rwa [zero_mul] at h2
  push Not at hB
  obtain ⟨τU, ζU, hptU, hne⟩ := hB
  obtain ⟨τD, ζD, hptD, huD⟩ := hA
  have huU : up τU = true := by
    by_contra hu
    exact hne τU ζU hptU (by simpa using hu) rfl
  obtain ⟨rU, hrU, hpU⟩ := hroot τU ζU hptU
  obtain ⟨rD, hrD, hpD⟩ := hroot τD ζD hptD
  have hrne : rU ≠ rD := fun h => hne τD ζD hptD huD (by rw [hrD, hrU, h])
  obtain ⟨zU, hzU⟩ := hzO ζU (hprim τU ζU hptU)
  obtain ⟨a₂, ha₂, hfac, hδ⟩ := fact2 W hinj hp9 hs hs1 c (hprim τU ζU hptU) (hprim τD ζD hptD) hzU
    hrU hpU hrD hpD hrne hp0
  have hτne : τU ≠ τD := fun h => by rw [h, huD] at huU; exact Bool.false_ne_true huU
  have hτU : ∀ τ ζ, Pt c ζ τ → up τ = true → τ = τU := fun τ ζ hpt hu =>
    (hcard τU τD τ (hPt _ _ hptU) (hPt _ _ hptD) (hPt _ _ hpt) hτne).resolve_right fun h => by
      rw [h, huD] at hu; exact Bool.false_ne_true hu
  have hτD : ∀ τ ζ, Pt c ζ τ → up τ = false → τ = τD := fun τ ζ hpt hu =>
    (hcard τU τD τ (hPt _ _ hptU) (hPt _ _ hptD) (hPt _ _ hpt) hτne).resolve_left fun h => by
      rw [h, huU] at hu; exact Bool.false_ne_true hu.symm
  have hrr : ∀ τ ζ, Pt c ζ τ → constantCoeff (W.lev c ζ π') = algebraMap O LL rU ∨
      constantCoeff (W.lev c ζ π') = algebraMap O LL rD := by
    intro τ ζ hpt
    obtain ⟨e₁, he₁, -⟩ := hE τ ζ hpt
    have h0 := congrArg constantCoeff ((hfac ζ).symm.trans he₁)
    simp only [yR, map_mul, map_sub, constantCoeff_C, constantCoeff_X, zero_mul, mul_eq_zero,
      sub_eq_zero] at h0
    rcases h0 with (h0 | h0) | h0
    · exact absurd h0 (ha₂.map (algebraMap O LL)).ne_zero
    · exact Or.inl h0
    · exact Or.inr h0
  have hDr : ∀ τ ζ, Pt c ζ τ → up τ = false → constantCoeff (W.lev c ζ π') = algebraMap O LL rD :=
    fun τ ζ hpt hu => (hrr τ ζ hpt).resolve_left fun h => hne τ ζ hpt hu (h.trans hrU.symm)
  obtain ⟨uU, hyU, huU'⟩ := simple W hinj hp9 c (hprim τU ζU hptU) hrU
  obtain ⟨uD, hyD, huD'⟩ := simple W hinj hp9 c (hprim τD ζD hptD) hrD
  have DU := dv W hp9 hs1 c hpU
  have DD := dv W hp9 hs1 c hpD
  have hbU := hbS τU
  have hbD := hbS τD
  have hηD := hηb τD
  by_cases hcase : b τD + S + 2 * η < b τU
  · have hΛu : IsUnit (algebraMap (LetA O n) W.EE (Eπ ^ h')) := by rw [map_pow]; exact hEu.pow _
    set a₀ : LetA O n := letE c * ((π' - algebraMap O (LetA O n) rU) ^ (h' - b τU) *
      (π' - algebraMap O (LetA O n) rD) ^ (h' + (b τD + S))) with ha₀
    have ha₀Δ : a₀ ∈ W.AΔ := W.AΔ.mul_mem (letE_mem W c) (W.AΔ.mul_mem
      (W.AΔ.pow_mem (W.AΔ.sub_mem hπΔ (W.AΔ.algebraMap_mem _)) _)
      (W.AΔ.pow_mem (W.AΔ.sub_mem hπΔ (W.AΔ.algebraMap_mem _)) _))
    have hea₀ : (letE c : LetA O n) * a₀ = a₀ := by rw [ha₀, ← mul_assoc, CrystallineExponents.letE_mul_self]
    have hΛ₀ : algebraMap (LetA O n) W.EE (Eπ ^ h') *
        ((↑hΛu.unit⁻¹ : W.EE) * algebraMap (LetA O n) W.EE a₀) = algebraMap (LetA O n) W.EE a₀ := by
      rw [← mul_assoc, hΛu.mul_val_inv, one_mul]
    have hlev₀ : ∀ ζ, W.lev c ζ a₀ = yR W π' c rU ζ ^ (h' - b τU) * yR W π' c rD ζ ^ (h' + (b τD + S)) := by
      intro ζ
      rw [ha₀, map_mul, lev_letE, one_mul, map_mul, map_pow, map_pow, map_sub, map_sub, lev_alg, lev_alg]
      rfl
    have hvanD : ∀ τ ζ, Pt c ζ τ → constantCoeff (W.lev c ζ π') = algebraMap O LL rD →
        ∀ i < h' + (b τD + S), coeff i (W.lev c ζ a₀) = 0 := by
      intro τ ζ hpt hr
      obtain ⟨u, hyu, -⟩ := simple W hinj hp9 c (hprim τ ζ hpt) hr
      rw [hlev₀, mul_comm]
      exact van_of_dvd hyu _
    have hN := memNL0 W T₂ Pt π' Eπ h' c ha₀Δ hea₀ hΛ₀ x hx fun τ ζ hpt => by
      cases hu : up τ
      · refine ⟨_, hvanD τ ζ hpt (hDr τ ζ hpt hu), low T₂ V₂ hd2 τ ζ hpt x hx _ ?_⟩
        have := hτD τ ζ hpt hu
        subst this
        simp only [hu]; push_cast; omega
      · have := hτU τ ζ hpt hu
        subst this
        refine ⟨h' - b τ, fun i hi => ?_, ?_⟩
        · rcases hrr τ ζ hpt with hr | hr
          · obtain ⟨u, hyu, -⟩ := simple W hinj hp9 c (hprim τ ζ hpt) hr
            rw [hlev₀]
            exact van_of_dvd hyu _ i hi
          · exact hvanD τ ζ hpt hr i (by omega)
        · rw [show (h' : ℤ) - ((h' - b τ : ℕ) : ℤ) = b τ by omega]
          exact hxU τ ζ hpt hu
    obtain ⟨m, a', y', hy', hGd, hcmp⟩ := compare W F hfr hc1 hc2 hj1 hj2 hMF1 hMF2 hW hNL V₂ hEu hh hE
      hea₀ hΛ₀ x hx hN
    have hy2 : ∀ j, W.map F (y' j) ∈ NcS W T₂ (c - 1) := fun j => u3downPf_map_NcS W F hc1 hc2 _ (hy' j)
    have hmap : ∀ o : Fin m → O, W.map F (∑ j, o j • y' j) = ∑ j, o j • W.map F (y' j) := by
      intro o
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => LinearMap.map_smul_of_tower _ _ _
    have hsumN : ∀ o : Fin m → O, ∑ j, o j • y' j ∈ NcS W T₁ (c - 1) := fun o =>
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hy' j)
    obtain ⟨o, ho1, ho2⟩ := caseB DU DD hyU huU' hyD huD' (δ := algebraMap O LL (rU - rD))
      (fun h => sub_ne_zero.2 hrne (hinj (h.trans (map_zero _).symm)))
      (by simp only [yR, map_sub]; ring) a' (fun j => valAt W T₁ c ζU (y' j))
      (fun j => valAt W T₂ c ζU (W.map F (y' j))) (valAt W T₂ c ζU x)
      (CrystallineExponents.filC_anti T₁ τU) (CrystallineExponents.filC_anti T₁ τD) h' (b τU) (b τD + S) η (by omega) hcase
      ((PD.p : LL) ^ (ρ + 2 * σ)) (fun o ho => by
        rw [← V₁.sum hptU _ o y' hy'] at ho ⊢
        rw [V₁.indep _ _ _ _ hptU hptD _ (hsumN o)] at ho ⊢
        have h0 := V₁.inj τD ζD hptD _ (hsumN o) (filC_top T₁ τD _ (fun i hi hJ => by
          have h := hd1 τD i hJ
          unfold deep at h
          simp only [huD, Bool.false_eq_true, if_false, Set.mem_union, Set.mem_Icc] at h
          omega) ho)
        refine ⟨h0, ?_⟩
        rw [← V₂.sum hptU _ o _ hy2, ← hmap]
        exact (V₂.ker τU ζU hptU _ (u3downPf_map_NcS W F hc1 hc2 _ (hsumN o))).2
          (UnivLinkPf.univLinkPf_map_PiNS W F hc1 hc2 π' 1 ((V₁.ker τD ζD hptD _ (hsumN o)).1 h0)))
      (by
        have := hGd τD ζD hptD
        rwa [funext fun j => V₁.indep _ _ _ _ hptD hptU _ (hy' j)] at this)
      (hGd τU ζU hptU) (fun i hi => by rw [hcmp τU ζU hptU i hi, hlev₀, mul_assoc])
    rw [← V₁.sum hptU _ o y' hy'] at ho1
    rw [← V₂.sum hptU _ o _ hy2, ← hmap] at ho2
    have hFN := u3downPf_map_NcS W F hc1 hc2 _ (hsumN o)
    have hd : W.map F (∑ j, o j • y' j) - ((PD.p : ℕ) : O) ^ (ρ + 2 * σ) • x ∈ PiNS W T₂ π' 1 := by
      refine (V₂.ker τU ζU hptU _ (Submodule.sub_mem _ hFN (Submodule.smul_mem _ _ hx))).1 ?_
      rw [sub_eq_add_neg, ← neg_smul, V₂.add τU ζU hptU _ hFN _ (Submodule.smul_mem _ _ hx),
        V₂.smul τU ζU hptU _ _ hx, ho2, map_neg, map_pow, map_natCast, neg_smul, add_neg_cancel]
    refine lifts_mono W F (Nat.add_le_add_left (le_max_left _ _) _) (core W F hfr hc1 hc2 hj1 hj2 hMF1
      hMF2 hM f x hx _ (hsumN o) _ hd (hC T₁ V₁ hd1 _ (hsumN o) fun τ ζ hpt hu => ?_) hI2 h1 y hy hα)
    have := hτU τ ζ hpt hu
    subst this
    rw [V₁.indep _ _ _ _ hpt hptU _ (hsumN o)]
    unfold Formalism.MainNotions.DeltaInvariantLattices.FilC at ho1 ⊢
    rwa [fildR_gap T₁ τ (η + 1) (b τ) (by have := hηb τ; omega) fun i h1 h2 hJ => by
      have h := hd1 τ i hJ
      unfold deep at h
      simp only [hu, if_true, Set.mem_union, Set.mem_Icc] at h
      omega]
  · obtain ⟨x₀, hx₀⟩ := hdn τD ζD hptD huD
    have hint := integ DU DD hyU huU' hyD huD' (δ := algebraMap O LL (rD - rU))
      (fun h => sub_ne_zero.2 hrne.symm (hinj (h.trans (map_zero _).symm)))
      (by simp only [yR, map_sub]; ring) ⟨a, ha⟩ x₀ (algebraMap O LL a₂) h' (b τU) (b τD + S) (by omega)
      (hup τU ζU hptU huU) (fun i hi => by rw [← hfac, ← map_pow]; exact hx₀ i (by omega))
    obtain ⟨y₀, hy₀, o₁, ho₁⟩ : ∃ y₀ ≤ yc, ∃ o₁ : O,
        algebraMap O LL o₁ = (PD.p : LL) ^ y₀ * (x₀ * algebraMap O LL a₂ ^ h') := by
      rcases lt_or_ge (b τU) (b τD + S) with h | h
      · obtain ⟨o₁, ho₁⟩ := hint (b τU) h
        exact ⟨0, Nat.zero_le _, o₁, by simpa using ho₁⟩
      · obtain ⟨o₁, ho₁⟩ := hint (b τD + S - 1) (by omega)
        exact ⟨yc, le_rfl, caseC PD.p (rD - rU) hδ hun _ (b τU) (b τD + S) (by omega) h o₁ ho₁ yc
          (hyc _ _ (by omega) (by omega) h)⟩
    obtain ⟨o, ho⟩ : ∃ o : O, algebraMap O LL o = (PD.p : LL) ^ y₀ * x₀ := by
      obtain ⟨a₃, ha₃⟩ := ha₂.exists_right_inv
      refine ⟨o₁ * a₃ ^ h', ?_⟩
      rw [map_mul, ho₁, mul_assoc, mul_assoc, map_pow, ← mul_pow, ← map_mul, ha₃, map_one, one_pow,
        mul_one]
    set aN : LetA O n := ((PD.p : ℕ) : O) ^ y₀ • a - o • (letE c * Eπ ^ h') with haN
    have haNΔ : aN ∈ W.AΔ := W.AΔ.sub_mem (W.AΔ.smul_mem ha _)
      (W.AΔ.smul_mem (W.AΔ.mul_mem (letE_mem W c) (W.AΔ.pow_mem hEΔ _)) _)
    have heN : (letE c : LetA O n) * aN = aN := by
      rw [haN, mul_sub, mul_smul_comm, mul_smul_comm, hea, ← mul_assoc, CrystallineExponents.letE_mul_self]
    have hΛN : algebraMap (LetA O n) W.EE (Eπ ^ h') *
        (((PD.p : ℕ) : O) ^ y₀ • f - o • algebraMap (LetA O n) W.EE (letE c)) =
        algebraMap (LetA O n) W.EE aN := by
      rw [haN, mul_sub, mul_smul_comm, mul_smul_comm, hΛ, map_sub, algE_smul, algE_smul, ← map_mul,
        mul_comm]
    have hlevN : ∀ ζ i, coeff i (W.lev c ζ aN) = (PD.p : LL) ^ y₀ *
        (coeff i (W.lev c ζ a) - x₀ * coeff i (W.lev c ζ (Eπ ^ h'))) := by
      intro ζ i
      rw [haN, map_sub, map_sub, lev_smul, lev_smul, map_mul, lev_letE, one_mul, ho, map_pow, map_natCast]
      ring
    have hN := memNL0 W T₂ Pt π' Eπ h' c haNΔ heN hΛN x hx fun τ ζ hpt => by
      cases hu : up τ
      · obtain ⟨u, hyu, -⟩ := simple W hinj hp9 c (hprim τ ζ hpt) (hDr τ ζ hpt hu)
        have ht := DD.transfer hyD huD' hyu (h' + b τD + S) ⟨a, ha⟩ ⟨Eπ ^ h', W.AΔ.pow_mem hEΔ _⟩ x₀ hx₀
        refine ⟨h' + b τD + S, fun i hi => ?_, low T₂ V₂ hd2 τ ζ hpt x hx _ ?_⟩
        · rw [hlevN, show coeff i (W.lev c ζ a) = x₀ * coeff i (W.lev c ζ (Eπ ^ h')) from ht i hi,
            sub_self, mul_zero]
        · have := hτD τ ζ hpt hu
          subst this
          simp only [hu]; push_cast; omega
      · have := hbS τ
        obtain ⟨e₁, he₁, -⟩ := hE τ ζ hpt
        refine ⟨h' - b τ, fun i hi => ?_, ?_⟩
        · have h2 := van_of_dvd (G := 1) he₁ h' i (by omega)
          rw [mul_one, ← map_pow] at h2
          rw [hlevN, hup τ ζ hpt hu i (by omega), h2, mul_zero, sub_zero, mul_zero]
        · rw [show (h' : ℤ) - ((h' - b τ : ℕ) : ℤ) = b τ by omega]
          exact hxU τ ζ hpt hu
    have hK2 := letE_inv W T₂ Pt π' Eπ h' c hEΔ (mkL W T₂ π' c x hx)
    refine lifts_mono W F (Nat.add_le_add_left (hy₀.trans (le_max_right _ _)) _)
      (combine W F hMF2 hM ρ y₀ o ⟨_, h1⟩ ⟨_, (Submodule.mem_inf.1 hK2).1⟩
        ⟨_, ModelFPf.NL_le_LamLA W T₂ π' Eπ h' c Pt hN⟩ (Subtype.ext ?_) (fun z hz hαz => ?_)
        (fun z hz hαz => ?_) y hy hα hyI)
    · simp only [Submodule.coe_add, Submodule.coe_smul, TensorProduct.sub_tmul,
        ← TensorProduct.smul_tmul']
      abel
    · exact core W F hfr hc1 hc2 hj1 hj2 hMF1 hMF2 hM _ x hx x₁ hx₁ ρ hdiff
        (letE_inv W T₁ Pt π' Eπ h' c hEΔ _) hK2 _ z hz hαz
    · exact u3upPf_lift W F Pt π' Eπ h' M ρ c _ _ hMF2 hM hW hNL hG1 hG2 _ _ hN z hz hαz
end Formalism.MainNotions.N.Ln34.LevelExpansions
