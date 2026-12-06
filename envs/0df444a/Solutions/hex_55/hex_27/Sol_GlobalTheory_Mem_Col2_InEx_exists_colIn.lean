-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.InEx.exists_colIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:30:22.289599+00:00
-- url     : https://prove2.me/submissions/331df09a-4c9f-47d9-bb9f-d1ad3532f346

import Mathlib
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_Columns_RowFormsSel
import Definitions.hex_ae.hex_29.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsHalfPtIff
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_6d.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HermitianCodeWordWeilElementMemQuadraticField
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_a2.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGaloisGe
import Definitions.hex_c2.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsTwistOfIsDelta
import Definitions.hex_e8.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmInverseHalfDifferentMulRelativeDifferent
import Definitions.hex_41.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonField
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_09.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotMemVGsOfMemQE
import Definitions.hex_aa.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntMulMemInvHalfDifferent
import Definitions.hex_f4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalAdditiveCharApply
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Definitions.hex_a8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResCharConj
import Definitions.hex_c2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColumnInputAssembled
import Theorems.hex_c1.hex_07.Thm_GlobalTheory_Mem_Col2_InEx_valuation_pr_incA_xi0_eq_one_of_unitAA
import Theorems.hex_54.hex_df.Thm_GlobalTheory_Mem_Col2_InEx_root_mem
import Theorems.hex_2d.hex_ed.Thm_GlobalTheory_Mem_Col2_InEx_exists_ram_of_mem_QE
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_58.hex_40.Thm_Formalism_HC_An_Induces_unique
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_35.hex_6b.Thm_GlobalTheory_CharVal_MaxV_unique
import Theorems.hex_c9.hex_4d.Thm_GlobalTheory_EX_PairWin_one_lt
import Theorems.hex_d1.hex_f7.Thm_GlobalTheory_GO_PlTie_WtEq_unique
import Theorems.hex_c0.hex_f8.Thm_GlobalTheory_Glob_ExtraTie_ne_zero
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_7d.hex_fb.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TensorNormSquareBounds_IsTensorMap_unique
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_0a.hex_20.Thm_GlobalTheory_Mem_Base_fields_embC
import Theorems.hex_8b.hex_c6.Thm_GlobalTheory_Mem_Chr_IsDelta_unitary
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_23.hex_a5.Thm_GlobalTheory_Mem_Col2_Reads_inj
import Theorems.hex_be.hex_1c.Thm_GlobalTheory_Mem_Col2_exists_chIdx
import Theorems.hex_f1.hex_f9.Thm_GlobalTheory_Mem_DatHecke_g_mem_of_mem_vG
import Theorems.hex_9c.hex_84.Thm_GlobalTheory_Mem_DatHecke_mem_vG
import Theorems.hex_37.hex_a5.Thm_GlobalTheory_Mem_DatHecke_mem_vGs
import Theorems.hex_63.hex_ec.Thm_GlobalTheory_Mem_Pre_g_cond
import Theorems.hex_07.hex_19.Thm_GlobalTheory_Mem_ReadEx_exists_reads_tup
import Theorems.hex_4f.hex_e3.Thm_GlobalTheory_Published_IsArtinMap_unique
import Theorems.hex_da.hex_be.Thm_GlobalTheory_Published_IsHilbertClassField_unique
import Theorems.hex_e5.hex_52.Thm_GlobalTheory_ThetaConj_CjF_unique
import Theorems.hex_4b.hex_eb.Thm_GlobalTheory_TrueChars_exists_trueChars
import Theorems.hex_4e.hex_c5.Thm_GlobalTheory_TrueChars_unit_of_valuation
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_3e.hex_e3.Thm_GlobalTheory_polyDerivLinear_apply
import Theorems.hex_95.hex_87.Thm_GlobalTheory_polyDeriv_C
import Theorems.hex_c7.hex_2e.Thm_GlobalTheory_polyDeriv_monomial
import Theorems.hex_6e.hex_33.Thm_GlobalTheory_polyDeriv_one
import Theorems.hex_5a.hex_23.Thm_GlobalTheory_polyDeriv_zero
import Theorems.hex_ab.hex_26.Thm_GlobalTheory_polyDeriv_zero_fun
import Theorems.hex_dc.hex_9a.Thm_P2M_Formalism_BasicNotions_Examples__PlacesToy_prime_mem_unique_e91ad699f71a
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.polyDerivLinear_apply
attribute [local simp] GlobalTheory.polyDeriv_C
attribute [local simp] GlobalTheory.polyDeriv_monomial
attribute [local simp] GlobalTheory.polyDeriv_one
attribute [local simp] GlobalTheory.polyDeriv_zero
attribute [local simp] GlobalTheory.polyDeriv_zero_fun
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain GlobalTheory.Mem.Col2
open Formalism.L2.Col (IsSel QE rowSG qOf XiUnitAt)
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.InEx
namespace GlobalTheory.Mem.Col2.InEx
theorem _root_.solution (B : Base) (X : PreX B.toPre) (f : Top.Fr B.toPre) (hX : Oriented X f.P)
    (hsp : letI := B.host.cmStar; DiagSpaces B.sp) (hdu : ∀ u, (B.duStar u : ℝ) = duStarOf B.host (B.hcW u))
    (S : Set ℕ) (hT : ∀ u, B.T u ∈ S) (hg : ∀ i, B.host.g i ∈ S) (hram : ∀ p : ℕ, p.Prime → p ∣ B.host.condN → p ∈ S)
    (Ξ : Set (HChar B.host.E)) (hfin : Ξ.Finite) (h1 : 1 ∈ Ξ) (hd : f.del ∈ Ξ) (hd' : f.del' ∈ Ξ)
    (htw : ∀ ξ ∈ Ξ, Chr.IsTwist B.host S ξ) (hold : ∀ ξ ∈ Ξ, Holds B.embLL (2 * B.R.m) ξ)
    (hmu : ∀ j, (f.mu0 j).ValuesIn 0 B.embLL) (heta : f.eta.ValuesIn (1 / 2) B.embLL)
    (hsq : ∀ i, ∃ s : B.LL, s ^ 2 = (B.host.g i : B.LL))
    (sel : HeightOneSpectrum (𝓞 B.host.F) → HeightOneSpectrum (𝓞 B.host.E)) (hsel : IsSel B.fields sel)
    (J : AmbIn B.host) (hJ : J.Ok) :
    ∃ I : ColIn B X, I.Ok ∧ I.C = f ∧ I.S = S ∧ Set.range I.xi = Ξ ∧ I.sel = sel ∧ I.J = J ∧
      ∀ a, (I.cst a).M = B.R.m ∧ (I.cst a).A = B.R.m ∧ (I.cst a).B = B.R.m ∧
        ∀ P, P.1 ∉ (B.primes X).vGs → (I.cst a).D P = 2 * B.R.m := by
  classical
  obtain ⟨hF, hP, -, -, -⟩ := base_fields_primes_ok B X
  have hemb : B.fields.embC B.embLL = embPsi B.host := funext B.fields_embC
  have hbar : ∀ k w, w ∈ (B.primes X).vG k ↔ f.P.Div k w := fun k w => by
    rw [DatHecke.mem_vG hP, ← hX k w]
    exact iff_of_eq (congrArg (· ∈ w.asIdeal) (RingOfIntegers.ext (B.fields_conjO_coe _)))
  have hdp : B.host.d.Prime := B.host.hyp.2.1
  have hvG : ∀ w ∈ (B.primes X).vGs, w.valuation B.host.E B.host.xi0 = 1 := fun w hw => by
    obtain ⟨k, hk⟩ := (DatHecke.mem_vGs w).1 hw
    refine valuation_pr_incA_xi0_eq_one_of_unitAA B.toPre w fun hm => ?_
    have e := Examples₂.PlacesToy.prime_mem_unique w hdp (B.host.g_prime k) hm (DatHecke.g_mem_of_mem_vG hP hk)
    have h2 := Nat.mod_mod_of_dvd (B.host.g k) (Dvd.intro_left _ rfl : B.host.d ∣ B.host.QS * B.host.q * B.host.d)
    rw [B.g_cond k, ← e, Nat.mod_self, Nat.mod_eq_of_lt hdp.one_lt] at h2
    exact one_ne_zero h2
  obtain ⟨Ch, hC, hCt, hCw⟩ := GlobalTheory.TrueChars.exists_trueChars B.fields (B.primes X) hF hP B.R.m B.embLL
    (fun j τ => (B.hc τ).e j) f.mu0 f.eta ⟨f.isEta.unitary, f.isEta.unr, f.isEta.res, hemb ▸ f.isEta.inf⟩ f.W.om f.W.gen
    (fun i => by
      have a1 := X.g_big i
      have a2 := B.R.m_add_three_le_k
      have a3 : 2 ≤ B.R.f := by
        have : 0 < B.R.n := B.R.ord_pos
        unfold Ranks.f
        omega
      show _ < B.host.g i - 1
      nlinarith)
    (fun j => (f.isMu0 j).unitary) (fun j => (f.isMu0 j).triv) (fun j => hemb ▸ (f.isMu0 j).inf)
    (fun j => (f.isMu0 j).unr) (fun j => (f.isMu0 j).tame) (fun j i w hw => (f.isMu0 j).atg i w ((hbar i w).1 hw))
    hmu heta (fun i z hz => by
      have h0 : B.host.g i * (B.host.g i - 1) ≠ 0 :=
        mul_ne_zero (B.host.g_prime i).ne_zero (by have := (B.host.g_prime i).two_le; omega)
      refine root_mem _ h0 ?_ hz
      obtain ⟨x, -, hx⟩ := B.roots_Ks (B.host.g i * (B.host.g i - 1)) (by fin_cases i <;> simp)
      exact ⟨x, hx⟩)
    B.host.xi0 (hermitianCodeWord_weil_element_mem_quadraticField B) hvG
  have hex : ∀ a : Ξ, ∃ μ : Formalism.L2.DIV.Tup B.host.F B.host.E B.LL S,
      Reads B.embLL (μ.1 : Formalism.L2.DIV.Chr B.host.F B.host.E B.LL) a.1 := fun a =>
    (ReadEx.exists_reads_tup B.R B.host B.LL B.embLL S).2 a.1 (htw _ a.2) (hold _ a.2).1
  choose tup htup using hex
  have hidx := fun a : Ξ => exists_chIdx hF hP Ch sel hsel hg (tup a) ⟨B.embLL, B.host.xi0, f.mu0⟩ (fun j τ => (B.hc τ).e j)
    (fun j τ => (B.hc τ).e_int j) f.eta hCt hCw
    (fun P => GlobalTheory.TrueChars.unit_of_valuation P.1 (by
      rcases Finset.mem_union.1 P.2 with h | h
      · exact hvG _ h
      · obtain ⟨P', a1, a2⟩ := exists_ram_of_mem_QE B hsel (tup a) (htw _ a.2) (htup a) h
        obtain ⟨-, b1, -, b2⟩ := (htw _ a.2).2.2.2 P' a1
        rw [← a2] at b1 b2
        refine valuation_pr_incA_xi0_eq_one_of_unitAA B.toPre _ fun hm => b2 ?_
        rw [← Examples₂.PlacesToy.prime_mem_unique P.1 hdp b1 hm (Ideal.absNorm_mem _)]
        exact hram _ hdp (dvd_mul_left _ _)))
    B.R.m B.R.m B.R.m (2 * B.R.m) le_rfl le_rfl le_rfl le_rfl
    (fun P => by
      rcases Finset.mem_union.1 P.2 with h | h
      · obtain ⟨k, hk⟩ := (DatHecke.mem_vGs P.1).1 h
        rw [show qOf P.1 = B.host.g k from hP.vG_norm k P.1 hk]
        exact hsq k
      · obtain ⟨P', a1, a2⟩ := exists_ram_of_mem_QE B hsel (tup a) (htw _ a.2) (htup a) h
        rw [show qOf P.1 = _ from a2]
        exact ((hold _ a.2).2 P' a1).1)
    (fun P hn => by
      obtain ⟨P', a1, a2⟩ := exists_ram_of_mem_QE B hsel (tup a) (htw _ a.2) (htup a)
        ((Finset.mem_union.1 P.2).resolve_left hn)
      rw [show qOf P.1 = _ from a2]
      exact ((hold _ a.2).2 P' a1).2)
  choose cst idx c1 c2 c3 c4 c5 c6 _ using hidx
  have := hfin.fintype
  exact ⟨{
      C := f
      Ch := Ch
      sel := sel
      S := S
      ι := Ξ
      tup := tup
      tup_inj := fun a b e => Subtype.ext ((htup a).unique (e ▸ htup b))
      mu0 := ⟨1, h1⟩
      muStar := ⟨_, hd⟩
      muStar' := ⟨_, hd'⟩
      trueColumn_tuple_trivial_eq_one := Subtype.ext ((htup ⟨1, h1⟩).inj (reads_one _))
      xi := Subtype.val
      cst := cst
      idx := idx
      J := J },
    ⟨hsp, hC, hCt, hCw, hbar, hsel, hT, hg, hram, htup, rfl, rfl, c1, c6, hJ, hdu⟩, rfl, rfl, Subtype.range_coe, rfl, rfl,
    fun a => ⟨c2 a, c3 a, c4 a, c5 a⟩⟩
end GlobalTheory.Mem.Col2.InEx
