-- Prove2me | solution 1 for GlobalTheory.UnitaryContainsType.exists_intertwining_of_minimal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:53:50.59541+00:00
-- url     : https://prove2.me/submissions/87db4aaa-8b13-419d-b03c-a62013f34a89

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_78.hex_da.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsHighestWeightIrreducibleUnitaryRepU
import Definitions.hex_61.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHarishChandraTypeDualWeylModuleFockNorm
import Definitions.hex_5a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntertwinerOfSameHarishChandraParamUnitary
import Definitions.hex_41.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIrreducibleSmallRepUnitary
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasModelOfAntitone
import Definitions.hex_15.hex_af.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsGoodFamily
import Definitions.hex_31.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryGroupFiniteDimensionalRepContainsHighestW
import Theorems.hex_74.hex_67.Thm_GlobalTheory_UnitaryContainsType_weight_int_dom
import Theorems.hex_0f.hex_df.Thm_GlobalTheory_UnitaryContainsType_restr_apply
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
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_c5.hex_5c.Thm_GlobalTheory_Branching_isIrreducible_smallRep_unitary
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_bf.hex_06.Thm_GlobalTheory_CompactDS_exists_isHCTypeU
import Theorems.hex_15.hex_5d.Thm_GlobalTheory_CompactDS_ujset_eq
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_5d.hex_0e.Thm_GlobalTheory_DefU_AU_hasWt_mk
import Theorems.hex_cc.hex_28.Thm_GlobalTheory_DefiniteCheck_lowK_const
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_28.hex_d3.Thm_GlobalTheory_NablaType_exists_isHCTypeU_nablaSq
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_e1.hex_e2.Thm_GlobalTheory_UnitaryHighestWeightUnique_exists_equiv_of_isHCTypeU
import Theorems.hex_7a.hex_65.Thm_GlobalTheory_UnitaryHighestWeight_exists_isHCTypeU
import Theorems.hex_ca.hex_a2.Thm_GlobalTheory_exists_invariant_core_of_continuous_coeff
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
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.DefU.AU.hasWt_mk
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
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


attribute [local simp] GlobalTheory.UnitaryContainsType.restr_apply

set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.UnitaryContainsType
namespace GlobalTheory.UnitaryContainsType
theorem _root_.solution {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V)
    (hc : ∀ (l : Module.Dual ℂ V) (v : V), Continuous fun u => l (ρ u v))
    (S : Submodule ℂ V) (hS0 : S ≠ ⊥) (hS : ∀ g, ∀ v ∈ S, ρ g v ∈ S)
    (hmin : ∀ S' : Submodule ℂ V, S' ≤ S → (∀ g, ∀ v ∈ S', ρ g v ∈ S') → S' = ⊥ ∨ S' = S) :
    ∃ (lam : DomWeight n) (f : (GlobalTheory.Branching.smallRep (GlobalTheory.Branching.unitaryIncl n) lam).IntertwiningMap ρ),
      f ≠ 0 := by
  classical
  set σ := restr ρ S hS with hσ
  have hcS : ∀ (l : Module.Dual ℂ S) (v : S), Continuous fun u => l (σ u v) := by
    intro l v
    obtain ⟨L, hL⟩ := LinearMap.exists_extend l
    have e : (fun u => l (σ u v)) = fun u => L (ρ u v) := by
      funext u
      rw [← hL]
      rfl
    rw [e]
    exact hc L v
  obtain ⟨c, hcinv⟩ := GlobalTheory.exists_invariant_core_of_continuous_coeff σ hcS
  letI : NormedAddCommGroup S := c.toNormedAddCommGroup
  letI : InnerProductSpace ℂ S := InnerProductSpace.ofCore c.toCore
  haveI : Nontrivial S := Submodule.nontrivial_iff_ne_bot.2 hS0
  have hcont : ∀ v : S, Continuous fun u : Matrix.unitaryGroup (Fin n) ℂ => σ u v := by
    intro v
    let b := Module.finBasis ℂ S
    have e : (fun u : Matrix.unitaryGroup (Fin n) ℂ => σ u v) = fun u => ∑ i, b.coord i (σ u v) • b i := by
      funext u
      exact (b.sum_repr (σ u v)).symm
    rw [e]
    exact continuous_finset_sum _ fun i _ => (hcS (b.coord i) v).smul continuous_const
  let π : Matrix (Fin n) (Fin n) ℂ → (S →L[ℂ] S) := fun g =>
    if hg : g ∈ Matrix.unitaryGroup (Fin n) ℂ then LinearMap.toContinuousLinearMap (σ ⟨g, hg⟩) else 0
  have hπu : ∀ g (hg : g ∈ Matrix.unitaryGroup (Fin n) ℂ) (v : S), π g v = σ ⟨g, hg⟩ v := by
    intro g hg v
    simp [π, hg]
  have hπ : Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset (Formalism.MainNotions.S.allPos n)) π := by
    rw [GlobalTheory.CompactDS.ujset_eq]
    refine ⟨⟨?_, fun a ha b hb => ?_⟩, fun g hg v => ?_, fun v => ?_⟩
    · ext1 v
      rw [hπu 1 (one_mem _)]
      show (σ 1) v = v
      rw [map_one]
      rfl
    · ext1 v
      rw [ContinuousLinearMap.comp_apply, hπu _ (mul_mem ha hb), hπu _ ha, hπu _ hb]
      show σ (⟨a, ha⟩ * ⟨b, hb⟩) v = _
      rw [map_mul]
      rfl
    · rw [hπu g hg, norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ)]
      congr 2
      exact hcinv _ v v
    · rw [continuousOn_iff_continuous_restrict]
      exact (hcont v).congr fun u => (hπu u.1 u.2 v).symm
  have hirr : ∀ S' : Submodule ℂ S, (∀ g ∈ PI.UpqRep.UJset (PI.UpqRep.allPos n), ∀ v ∈ S', π g v ∈ S') →
      S' = ⊥ ∨ S' = ⊤ := by
    intro S' hS'
    have hS'' : ∀ (u : Matrix.unitaryGroup (Fin n) ℂ), ∀ v ∈ S', σ u v ∈ S' := by
      intro u v hv
      have hu : (u : Matrix (Fin n) (Fin n) ℂ) ∈ PI.UpqRep.UJset (PI.UpqRep.allPos n) := by
        have e : PI.UpqRep.UJset (PI.UpqRep.allPos n) = Formalism.MainNotions.S.UJset (Formalism.MainNotions.S.allPos n) := rfl
        rw [e, GlobalTheory.CompactDS.ujset_eq]
        exact u.2
      have := hS' _ hu v hv
      rwa [hπu _ u.2] at this
    let M := S'.map S.subtype
    have hM : ∀ g, ∀ v ∈ M, ρ g v ∈ M := by
      rintro g _ ⟨y, hy, rfl⟩
      exact ⟨σ g y, hS'' g y hy, rfl⟩
    rcases hmin M (Submodule.map_subtype_le S S') hM with h | h
    · left
      exact Submodule.map_injective_of_injective S.injective_subtype (h.trans (Submodule.map_bot _).symm)
    · right
      exact Submodule.map_injective_of_injective S.injective_subtype (h.trans (Submodule.map_subtype_top S).symm)
  obtain ⟨u, hu⟩ := GlobalTheory.UnitaryHighestWeight.exists_isHCTypeU n S π hπ hirr
  have hu' : Formalism.MainNotions.S.IsHCTypeU n u π := hu
  obtain ⟨hint, hdom⟩ := weight_int_dom hu'.2.2.1 hu'.2.2.2

  choose w hw using hint
  have hadj : ∀ a b : Fin n, a.val + 1 = b.val → w b ≤ w a := fun a b h => by
    have := hdom a b h
    rw [hw, hw] at this
    exact_mod_cast this
  have hanti : Antitone w := by
    intro i j hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.1 hij)
    induction d generalizing j with
    | zero =>
      have : j = i := Fin.ext (by omega)
      rw [this]
    | succ d ih =>
      have hj' : i.val + d < n := by omega
      have h1 := ih (j := ⟨i.val + d, hj'⟩) (Fin.le_def.2 (by simp)) rfl
      have h2 := hadj ⟨i.val + d, hj'⟩ j (by simp only; omega)
      exact h2.trans h1
  let lam : DomWeight n := ⟨w, hanti⟩
  have hul : u = fun i => ((lam.w i : ℤ) : ℝ) + ((rhoVec n i : ℚ) : ℝ) := by
    funext i
    have h := hw i
    rw [show Formalism.MainNotions.S.allPos n = fun _ => true from rfl, GlobalTheory.DefiniteCheck.lowK_const] at h
    simp only [lam, rhoVec]
    push_cast
    linarith
  obtain ⟨H, _, _, π₂, e, hπ₂, he, hmem, hint2⟩ := GlobalTheory.NablaType.exists_isHCTypeU_nablaSq n lam
  rw [← hul] at hπ₂
  obtain ⟨A, hA⟩ := GlobalTheory.UnitaryHighestWeightUnique.exists_equiv_of_isHCTypeU n u S H π π₂ hu' hπ₂
  let G0 : S →ₗ[ℂ] nablaSq ℂ n lam :=
    LinearMap.codRestrict (nablaSq ℂ n lam) (e ∘ₗ A.toLinearMap) (fun x => hmem (A x))
  have hG0 : ∀ (g : Matrix.unitaryGroup (Fin n) ℂ) (x : S),
      G0 (σ g x) = GlobalTheory.Branching.smallRep (GlobalTheory.Branching.unitaryIncl n) lam g (G0 x) := by
    intro g x
    apply Subtype.ext
    show e (A (σ g x)) = sqAct ℂ n lam (GlobalTheory.Branching.unitaryIncl n g) (e (A x))
    rw [← hint2 (GlobalTheory.Branching.unitaryIncl n g) g.2 (A x), GlobalTheory.Branching.unitaryIncl_coe, ← hA _ g.2 x, hπu _ g.2 x]
  have hinj : Function.Injective G0 := by
    intro x y hxy
    have : e (A x) = e (A y) := congrArg Subtype.val hxy
    exact A.injective (he this)
  let G : σ.IntertwiningMap (GlobalTheory.Branching.smallRep (GlobalTheory.Branching.unitaryIncl n) lam) :=
    G0.intertwiningMap_of_isIntertwiningMap _ _ hG0
  haveI := GlobalTheory.Branching.isIrreducible_smallRep_unitary n lam
  have hsurj : Function.Surjective G := by
    rcases Representation.IsIrreducible.surjective_or_eq_zero G with h | h
    · exact h
    · exfalso
      obtain ⟨x, hx⟩ := exists_ne (0 : S)
      apply hx
      apply hinj
      rw [map_zero]
      exact congrArg (fun T => T x) (congrArg DFunLike.coe h)
  let F : S ≃ₗ[ℂ] nablaSq ℂ n lam := LinearEquiv.ofBijective G0 ⟨hinj, hsurj⟩
  have hF : ∀ (g : Matrix.unitaryGroup (Fin n) ℂ) (y : nablaSq ℂ n lam),
      F.symm (GlobalTheory.Branching.smallRep (GlobalTheory.Branching.unitaryIncl n) lam g y) = σ g (F.symm y) := by
    intro g y
    apply F.injective
    rw [LinearEquiv.apply_symm_apply]
    show _ = G0 (σ g (F.symm y))
    rw [hG0]
    congr 1
    exact (F.apply_symm_apply y).symm
  let f0 : nablaSq ℂ n lam →ₗ[ℂ] V := S.subtype ∘ₗ F.symm.toLinearMap
  refine ⟨lam, f0.intertwiningMap_of_isIntertwiningMap _ _ fun g y => ?_, ?_⟩
  · show ((F.symm (GlobalTheory.Branching.smallRep (GlobalTheory.Branching.unitaryIncl n) lam g y) : S) : V) = ρ g (F.symm y : V)
    rw [hF]
    rfl
  · intro h0
    obtain ⟨y, hy⟩ := exists_ne (0 : nablaSq ℂ n lam)
    apply hy
    have h1 : f0 y = 0 := congrArg (fun T => T y) (congrArg DFunLike.coe h0)
    have h2 : F.symm y = 0 := by
      apply Subtype.ext
      exact h1
    simpa using congrArg F h2
end GlobalTheory.UnitaryContainsType
