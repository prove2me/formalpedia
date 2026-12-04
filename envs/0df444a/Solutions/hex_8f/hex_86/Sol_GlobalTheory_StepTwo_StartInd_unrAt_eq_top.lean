-- Prove2me | solution 1 for GlobalTheory.StepTwo.StartInd.unrAt_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:51:26.522864+00:00
-- url     : https://prove2.me/submissions/66307408-4d62-495f-8ee9-ece29623ef61

import Mathlib
import Definitions.hex_5c.hex_77.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Small2
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_cc.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaElementActsByScalar
import Definitions.hex_29.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOpenNormalSubgroupUnderInertia
import Definitions.hex_7a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCocycleChangeScalarsBack
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d4.hex_10.Thm_GlobalTheory_Published_TameQuotient_holds
import Theorems.hex_c1.hex_c6.Thm_GlobalTheory_TameQuot_mem_proKer
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
import Theorems.hex_15.hex_9b.Thm_ReciprocityTheory_Gal_Ine_le_Dec
import Theorems.hex_3e.hex_50.Thm_ReciprocityTheory_Gal_exists_isFrob
import Theorems.hex_19.hex_86.Thm_ReciprocityTheory_Gal_isClosed_Ine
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
  GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet GlobalTheory.TameQuot
open GlobalTheory GlobalTheory.StepTwo GlobalTheory.StepTwo.StartInd
namespace GlobalTheory.StepTwo.StartInd
theorem _root_.solution {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime]
    {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 F)} (hA : IsPlaceOver A v) (hl : ((l : ℕ) : 𝓞 F) ∉ v.asIdeal)
    {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
    [IsTopologicalAddGroup M] [ContinuousConstSMul R M] (rho : Representation R (G F Ω) M)
    (htriv : ∀ σ ∈ Ine (F := F) A, ∀ m, rho σ m = m) (htor : ∀ m : M, ∃ n : ℕ, l ^ n • m = 0)
    (hφ : ∀ φ : G F Ω, IsFrob A (normV v) φ → ∀ m, rho φ m = normV v • m → m = 0) :
    Formalism.GaloisCohomology.unrAt rho A = ⊤ := by
  rw [eq_top_iff]
  intro x _
  induction x using Submodule.Quotient.induction_on with
  | H c =>
  obtain ⟨-, -, -, -, ⟨γ, hγ⟩, hrel⟩ := TameQuotient_holds F Ω l A v hA hl
  obtain ⟨φ, hφ'⟩ := exists_isFrob (F := F) hA
  have hc : ∀ g h : Dec (F := F) A, c.1 (g * h) = c.1 g + rho g (c.1 h) := c.2.2
  have hc1 : c.1 1 = 0 := by
    have := hc 1 1
    simpa using this
  let ι : Ine (F := F) A →* Dec (F := F) A := Subgroup.inclusion (Ine_le_Dec A)
  let f : Ine (F := F) A →* Multiplicative M := MonoidHom.mk' (fun σ => Multiplicative.ofAdd (c.1 (ι σ))) fun a b => by
    rw [map_mul, hc, htriv _ (show ((ι a : Dec (F := F) A) : G F Ω) ∈ Ine (F := F) A from a.2), ofAdd_add]
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  have hf : Continuous f := continuous_ofAdd.comp (c.2.1.comp hι)
  have ho : IsOpen (f.ker : Set (Ine (F := F) A)) := (isOpen_discrete {1}).preimage hf
  have hcl : IsClosed (f.ker : Set (Ine (F := F) A)) := isClosed_singleton.preimage hf
  have : IsGalois F Ω := IsAlgClosure.isGalois F Ω
  have : CompactSpace (Ine (F := F) A) := isCompact_iff_compactSpace.1 (isClosed_Ine A).isCompact
  have hfin : Finite (Ine (F := F) A ⧸ f.ker) := Subgroup.quotient_finite_of_isOpen _ ho
  have hp : IsPGroup l (Ine (F := F) A ⧸ f.ker) := fun y => by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨n, hn⟩ := htor (c.1 (ι y))
    refine ⟨n, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, MonoidHom.mem_ker, map_pow]
    exact congrArg Multiplicative.ofAdd hn
  have hJ : ineKer F A l ≤ f.ker.map (Ine (F := F) A).subtype :=
    Subgroup.map_mono fun σ hσ => mem_proKer.1 hσ _ inferInstance ho (IsPGroup.iff_card.1 hp)
  have hker : ∀ σ : Ine (F := F) A, (σ : G F Ω) ∈ f.ker.map (Ine (F := F) A).subtype → f σ = 1 := fun σ h =>
    (Subgroup.mem_map_iff_mem (Ine (F := F) A).subtype_injective).1 h
  let γ' : Ine (F := F) A := ⟨γ, hγ.1⟩
  let φ' : Dec (F := F) A := ⟨φ, hφ'.1⟩
  have hγ0 : f γ' = 1 := by
    have h1 := hJ (hrel φ' (ι γ') hφ' hγ).2.1
    have h2 := hker ((γ' ^ normV v)⁻¹ * ⟨φ * γ * φ⁻¹, conj_mem_Ine hφ'.1 hγ.1⟩) (by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow] at h1 ⊢
      exact h1)
    rw [map_mul, map_inv, map_pow, inv_mul_eq_one] at h2
    have h3 : normV v • c.1 (ι γ') = c.1 (φ' * ι γ' * φ'⁻¹) := congrArg Multiplicative.toAdd h2
    have h4 := hc φ' φ'⁻¹
    rw [mul_inv_cancel, hc1] at h4
    have h5 : c.1 (φ' * ι γ' * φ'⁻¹) = rho φ (c.1 (ι γ')) := by
      rw [mul_assoc, hc, hc, htriv _ (show ((ι γ' : Dec (F := F) A) : G F Ω) ∈ Ine (F := F) A from hγ.1), map_add,
        add_left_comm, ← h4, add_zero]
    exact congrArg Multiplicative.ofAdd (hφ φ hφ' _ (h5.symm.trans h3.symm))
  have hall : Ine (F := F) A ≤ f.ker.map (Ine (F := F) A).subtype := by
    refine hγ.2.trans (Subgroup.topologicalClosure_minimal _ (sup_le ?_ hJ) ?_)
    · rw [Subgroup.zpowers_le]
      exact ⟨γ', hγ0, rfl⟩
    · exact (isClosed_Ine A).isClosedMap_subtype_val _ hcl
  refine (Submodule.Quotient.mk_eq_zero _).2 ((mem_coboundaries1 _ _).2 ⟨0, fun g => ?_⟩)
  have := hker ⟨g.1.1, g.2⟩ (hall g.2)
  rw [map_zero, sub_zero]
  exact congrArg Multiplicative.toAdd this
end GlobalTheory.StepTwo.StartInd
