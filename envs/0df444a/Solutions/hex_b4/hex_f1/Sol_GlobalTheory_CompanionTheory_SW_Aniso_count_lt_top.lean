-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Aniso.count_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:19:34.167314+00:00
-- url     : https://prove2.me/submissions/3ede4a10-a7a9-4deb-ab99-86eb24f5be81

import Mathlib
import Definitions.hex_3a.hex_c5.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_HypJ
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_14.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountable
import Definitions.hex_eb.hex_ef.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ArithmeticUnitaryGroupDiscrete
import Definitions.hex_ca.hex_23.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_BlockOneRightInjective
import Definitions.hex_1f.hex_61.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicUnitaryGroupLocallyCompactStatement
import Definitions.hex_71.hex_c3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WittExtensionGlobalStatement
import Definitions.hex_b7.hex_ec.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InvariantMeasureCompactCoverBoundStatement
import Definitions.hex_c5.hex_97.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FundamentalDomainOfSubgroupFromCosetRepsStatement
import Definitions.hex_10.hex_a6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarFundamentalDomainExistsUnitaryStatement
import Definitions.hex_d5.hex_4a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RationalGramAdelicCompactFiniteStatement
import Definitions.hex_12.hex_11.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramOrbitCompactRepresentativeStatement
import Definitions.hex_b7.hex_b5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HyperbolicAndBlockOneNondegenerateStatement
import Definitions.hex_07.hex_26.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteVolumeBlockOneExtension
import Theorems.hex_5f.hex_1d.Thm_GlobalTheory_CompanionTheory_SW_Aniso_mean_lt_top
import Theorems.hex_6e.hex_e9.Thm_GlobalTheory_CompanionTheory_SW_Aniso_mat_ratH
import Theorems.hex_3c.hex_ed.Thm_GlobalTheory_CompanionTheory_SW_Aniso_act_rat
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4d.hex_24.Thm_GlobalTheory_CompanionTheory_AdeleTop_adele_top
import Theorems.hex_73.hex_b1.Thm_GlobalTheory_CompanionTheory_SW_StabFirst_stab_first
import Theorems.hex_86.hex_2a.Thm_GlobalTheory_CompanionTheory_SW_TopK_topTens_props
import Theorems.hex_85.hex_9f.Thm_GlobalTheory_CompanionTheory_SW_WittE_IsIsom_comp
import Theorems.hex_45.hex_30.Thm_GlobalTheory_CompanionTheory_SW_rational_countable_discrete
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_95.hex_c2.Thm_GlobalTheory_T_adelic_unitary_group_locally_compact
import Theorems.hex_6d.hex_66.Thm_GlobalTheory_T_gram_orbit_compact_representative
import Theorems.hex_f3.hex_83.Thm_GlobalTheory_T_haar_fundamental_domain_exists_unitary
import Theorems.hex_33.hex_8e.Thm_GlobalTheory_T_hyperbolic_and_block_one_nondegenerate
import Theorems.hex_cf.hex_85.Thm_GlobalTheory_T_rational_gram_adelic_compact_finite
import Theorems.hex_58.hex_f1.Thm_GlobalTheory_T_witt_extension_global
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Aniso
namespace GlobalTheory.CompanionTheory.SW.Aniso
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → FinVol F E σ M J → ∀ t : F, t ≠ 0 → ∀ (μ : Measure (HA (AF F) σ (blockOne (algebraMap F E t) J))) (𝓕 : Set (HA (AF F) σ (blockOne (algebraMap F E t) J))), IsHaarH F E σ (M + 1) (blockOne (algebraMap F E t) J) μ → IsFDH F E σ (M + 1) (blockOne (algebraMap F E t) J) μ 𝓕 → ∀ Ω : Set (Fin 1 → Fin (M + 1) → AF F ⊗[F] E), IsCompact Ω → cntI σ _ μ 𝓕 {X | gramE σ (blockOne (algebraMap F E t) J) X = fun _ _ => algebraMap F E t} (Set.indicator Ω (fun _ => (1 : ℝ≥0∞))) < ⊤ := by
  intro F E _ _ _ _ _ σ hσ M J hJ hvol t ht μ 𝓕 hμ h𝓕 Ω hΩ
  have hJb : IsHermND σ (blockOne (algebraMap F E t) J) := (GlobalTheory.T.hyperbolic_and_block_one_nondegenerate F E σ hσ M J hJ).2 t ht
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := GlobalTheory.CompanionTheory.AdeleTop.adele_top F
  haveI := a1
  haveI := a2
  haveI := a3
  haveI : T2Space (AF F ⊗[F] E) := (GlobalTheory.CompanionTheory.SW.TopK.topTens_props F E σ hσ (AF F)).2.2.2.1
  haveI : Nontrivial (AF F) := inferInstanceAs (Nontrivial (Ainf F × Af F))
  haveI : Nontrivial (AF F ⊗[F] E) := inferInstance
  obtain ⟨tg, lc, sc, t2, bs, hact⟩ :=
    GlobalTheory.T.adelic_unitary_group_locally_compact F E σ hσ (M + 1) (blockOne (algebraMap F E t) J) hJb (AF F)
  obtain ⟨tg₁, lc₁, sc₁, t2₁, bs₁, -⟩ := GlobalTheory.T.adelic_unitary_group_locally_compact F E σ hσ M J hJ (AF F)
  haveI := tg
  haveI := lc
  haveI := sc
  haveI := t2
  haveI := bs
  haveI := tg₁
  haveI := lc₁
  haveI := sc₁
  haveI := t2₁
  haveI := bs₁
  obtain ⟨hcont, -, hmul, hgram⟩ := hact 1
  haveI : μ.IsHaarMeasure := hμ

  let e0E : Fin 1 → Fin (M + 1) → E := fun _ => Fin.cons 1 (fun _ => 0)
  let e0 : Fin 1 → Fin (M + 1) → AF F ⊗[F] E := ratTup (AF F) e0E
  have he0 : e0 = fun _ : Fin 1 => Fin.cons 1 (fun _ => 0) := by
    funext a i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [e0, e0E, ratTup]
    · simp [e0, e0E, ratTup]
  have hg0 : gramE σ (blockOne (algebraMap F E t) J) e0E = fun _ _ => algebraMap F E t := by
    funext a b
    simp [gramE, hE, hform, e0E, Fin.sum_univ_succ, blockOne]
  have hdet : (gramE σ (blockOne (algebraMap F E t) J) e0E).det ≠ 0 := by
    rw [Matrix.det_fin_one]
    have h00 : gramE σ (blockOne (algebraMap F E t) J) e0E 0 0 = algebraMap F E t :=
      congrFun (congrFun hg0 0) 0
    rw [h00]
    simpa using ht
  have hinj : Function.Injective (inclR (F := F) (E := E) (AF F)) := RingHom.injective _
  have hratinj : Function.Injective
      (ratTup (F := F) (AF F) : (Fin 1 → Fin (M + 1) → E) → (Fin 1 → Fin (M + 1) → AF F ⊗[F] E)) := by
    intro X Y h
    funext a i
    exact hinj (congrFun (congrFun h a) i)
  obtain ⟨hgr1, hgr2, -⟩ := GlobalTheory.T.rational_gram_adelic_compact_finite F E σ hσ (M + 1) (blockOne (algebraMap F E t) J) hJb
  obtain ⟨ι, hιc, hιm, hιs, hιr, -⟩ := GlobalTheory.CompanionTheory.SW.StabFirst.stab_first F E σ hσ M J hJ t ht (AF F)
  have hstab : ∀ h, h ∈ ι.range ↔ actW (AF F) σ (blockOne (algebraMap F E t) J) h e0 = e0 := by
    intro h
    rw [he0]
    exact hιs h

  have hinvact : ∀ (h : HA (AF F) σ (blockOne (algebraMap F E t) J)) (Y Z : Fin 1 → Fin (M + 1) → AF F ⊗[F] E),
      actW (AF F) σ (blockOne (algebraMap F E t) J) h Y = Z →
      actW (AF F) σ (blockOne (algebraMap F E t) J) h⁻¹ Z = Y := by
    intro h Y Z hYZ
    obtain ⟨-, hone, -, -⟩ := hact 1
    rw [← hYZ, ← hmul, inv_mul_cancel, hone]

  let Q : Set (Fin 1 → Fin (M + 1) → E) :=
    {X | gramE σ (blockOne (algebraMap F E t) J) X = fun _ _ => algebraMap F E t}
  have hrep : ∀ q : Q, ∃ g ∈ UJ (σ : E →+* E) (blockOne (algebraMap F E t) J),
      ∀ a, (g : Matrix (Fin (M + 1)) (Fin (M + 1)) E) *ᵥ q.1 a = e0E a := by
    intro q
    have hq : gramE σ (blockOne (algebraMap F E t) J) q.1 = gramE σ (blockOne (algebraMap F E t) J) e0E :=
      q.2.trans hg0.symm
    exact GlobalTheory.T.witt_extension_global F E σ hσ (M + 1) _ hJb 1 q.1 e0E hq (hq ▸ hdet)
  choose g hg hgq using hrep
  let r : Q → HA (AF F) σ (blockOne (algebraMap F E t) J) := fun q => ratH (AF F) σ _ (g q) (hg q)
  have hrq : ∀ q : Q, actW (AF F) σ (blockOne (algebraMap F E t) J) (r q) (ratTup (AF F) q.1) = e0 := by
    intro q
    rw [act_rat (AF F) σ _ (r q) (g q) (mat_ratH (AF F) σ _ (g q) (hg q))]
    show ratTup (AF F) _ = ratTup (AF F) e0E
    congr 1
    funext a
    exact hgq q a
  have hrq' : ∀ q : Q, actW (AF F) σ (blockOne (algebraMap F E t) J) (r q)⁻¹ e0 = ratTup (AF F) q.1 :=
    fun q => hinvact _ _ _ (hrq q)

  let f : HA (AF F) σ (blockOne (algebraMap F E t) J) → ℝ≥0∞ := fun h =>
    Set.indicator Ω (fun _ => (1 : ℝ≥0∞)) (actW (AF F) σ (blockOne (algebraMap F E t) J) h⁻¹ e0)
  have hfm : Measurable f := by
    have hc : Continuous fun h : HA (AF F) σ (blockOne (algebraMap F E t) J) =>
        actW (AF F) σ (blockOne (algebraMap F E t) J) h⁻¹ e0 :=
      hcont.comp (continuous_inv.prodMk continuous_const)
    have hcl : IsClosed Ω := hΩ.isClosed
    have : f = Set.indicator ((fun h : HA (AF F) σ (blockOne (algebraMap F E t) J) =>
        actW (AF F) σ (blockOne (algebraMap F E t) J) h⁻¹ e0) ⁻¹' Ω) (fun _ => (1 : ℝ≥0∞)) := by
      funext h
      by_cases hh : actW (AF F) σ (blockOne (algebraMap F E t) J) h⁻¹ e0 ∈ Ω
      · simp only [f]
        rw [Set.indicator_of_mem hh, Set.indicator_of_mem (show h ∈ ((fun h : HA (AF F) σ (blockOne (algebraMap F E t) J) => actW (AF F) σ (blockOne (algebraMap F E t) J) h⁻¹ e0) ⁻¹' Ω) from hh)]
      · simp only [f]
        rw [Set.indicator_of_notMem hh, Set.indicator_of_notMem (show h ∉ ((fun h : HA (AF F) σ (blockOne (algebraMap F E t) J) => actW (AF F) σ (blockOne (algebraMap F E t) J) h⁻¹ e0) ⁻¹' Ω) from hh)]
    rw [this]
    exact measurable_const.indicator (hcl.preimage hc).measurableSet
  have hf1 : ∀ x, f x ≤ 1 := by
    intro x
    simp only [f, Set.indicator]
    split_ifs <;> simp
  have hinv : ∀ p ∈ ι.range, ∀ x, f (p * x) = f x := by
    intro p hp x
    have hp' : p⁻¹ ∈ ι.range := ι.range.inv_mem hp
    have : actW (AF F) σ (blockOne (algebraMap F E t) J) (p * x)⁻¹ e0 =
        actW (AF F) σ (blockOne (algebraMap F E t) J) x⁻¹ e0 := by
      rw [mul_inv_rev, hmul, (hstab _).1 hp']
    simp only [f, this]
  obtain ⟨C₀, hC₀, hC₀p⟩ := GlobalTheory.T.gram_orbit_compact_representative F E σ hσ (M + 1) _ hJb 1 e0E hdet Ω hΩ
  have hsupp : ∀ x, f x ≠ 0 → ∃ p ∈ ι.range, ∃ c ∈ C₀⁻¹, x = p * c := by
    intro x hx
    have hxΩ : actW (AF F) σ (blockOne (algebraMap F E t) J) x⁻¹ e0 ∈ Ω := by
      by_contra hn
      exact hx (Set.indicator_of_notMem hn _)
    obtain ⟨c, hc, hce⟩ := hC₀p _ hxΩ (by rw [hgram]; exact hgr2 1 e0E)
    refine ⟨x * c, (hstab _).2 ?_, c⁻¹, Set.inv_mem_inv.2 hc, by group⟩
    rw [hmul]
    show actW (AF F) σ (blockOne (algebraMap F E t) J) x (actW (AF F) σ (blockOne (algebraMap F E t) J) c (ratTup (AF F) e0E)) = e0
    rw [hce, ← hmul, mul_inv_cancel]
    exact (hact 1).2.1 e0

  let Γ : Subgroup (HA (AF F) σ (blockOne (algebraMap F E t) J)) := HFinIn (AF F) σ (blockOne (algebraMap F E t) J)
  let Γ₁ : Subgroup (HA (AF F) σ J) := HFinIn (AF F) σ J
  haveI : Countable Γ := (GlobalTheory.CompanionTheory.SW.rational_countable_discrete F E σ hσ (M + 1) _ hJb).1
  have hmemΓ : ∀ γ : HA (AF F) σ (blockOne (algebraMap F E t) J),
      γ ∈ Γ ↔ HA.mat (AF F) σ _ γ ∈ HFin (AF F) σ (blockOne (algebraMap F E t) J) := fun γ => Iff.rfl
  have hmemΓ₁ : ∀ γ : HA (AF F) σ J, γ ∈ Γ₁ ↔ HA.mat (AF F) σ _ γ ∈ HFin (AF F) σ J := fun γ => Iff.rfl
  have hΓ : ∀ u ∈ Γ₁, ι u ∈ Γ := fun u hu => (hmemΓ _).2 ((hιr u).2 ((hmemΓ₁ u).1 hu))
  have hr : ∀ q, r q ∈ Γ := fun q => (hmemΓ _).2 (Subgroup.mem_map.2 ⟨g q, hg q, rfl⟩)
  have hQ : ∀ γ ∈ Γ, ∃! q : Q, γ * (r q)⁻¹ ∈ Γ ⊓ ι.range := by
    intro γ hγ
    obtain ⟨g₀, hg₀, hγ₀⟩ := Subgroup.mem_map.1 ((hmemΓ γ).1 hγ)
    have hinvm : HA.mat (AF F) σ _ γ⁻¹ = bc (inclR (F := F) (AF F)) g₀⁻¹ := by
      rw [map_inv, hγ₀]
      rfl
    have hX : actW (AF F) σ (blockOne (algebraMap F E t) J) γ⁻¹ e0 =
        ratTup (AF F) (fun a => ((g₀⁻¹ : GL _ E) : Matrix (Fin (M + 1)) (Fin (M + 1)) E) *ᵥ e0E a) :=
      act_rat (AF F) σ _ γ⁻¹ g₀⁻¹ hinvm e0E
    have hXQ : (fun a => ((g₀⁻¹ : GL _ E) : Matrix (Fin (M + 1)) (Fin (M + 1)) E) *ᵥ e0E a) ∈ Q := by
      show gramE σ _ _ = _
      rw [← hg0]
      have h1 := hgram γ⁻¹ e0
      rw [hX, hgr2] at h1
      have h2 : gramR (AF F) σ (blockOne (algebraMap F E t) J) e0 =
          (gramE σ (blockOne (algebraMap F E t) J) e0E).map (inclR (AF F)) := hgr2 1 e0E
      rw [h2] at h1
      exact Matrix.map_injective hinj h1
    refine ⟨⟨_, hXQ⟩, ?_, ?_⟩
    · refine ⟨Γ.mul_mem hγ (Γ.inv_mem (hr _)), (hstab _).2 ?_⟩
      rw [hmul, hrq', ← hX, ← hmul, mul_inv_cancel]
      exact (hact 1).2.1 e0
    · rintro q ⟨-, hq⟩
      have h1 := (hstab _).1 hq
      rw [hmul, hrq'] at h1
      have h2 := hinvact _ _ _ h1
      rw [hX] at h2
      exact Subtype.ext (hratinj h2).symm

  obtain ⟨⟨μ₁, hμ₁⟩, hall⟩ := hvol
  haveI : μ₁.IsHaarMeasure := hμ₁
  obtain ⟨𝓕₁, hm₁, hFD₁, hcov₁⟩ := ((GlobalTheory.T.haar_fundamental_domain_exists_unitary F E σ hσ M J hJ).2 μ₁ hμ₁).2.1
  have hfin : μ₁ 𝓕₁ < ⊤ := (hall μ₁ hμ₁).2 𝓕₁ hFD₁
  have key := mean_lt_top μ μ₁ ι hιc Γ Γ₁ hΓ 𝓕 h𝓕 𝓕₁ hm₁ hfin
    (fun u => by
      obtain ⟨γ, h1, h2⟩ := hcov₁ u
      exact ⟨γ, (hmemΓ₁ γ).2 h1, h2⟩)
    Q r hr hQ f hfm hf1 hinv C₀⁻¹ hC₀.inv hsupp
  have hrew : ∀ (h : HA (AF F) σ (blockOne (algebraMap F E t) J)) (q : Q), f (r q * h) =
      Set.indicator Ω (fun _ => (1 : ℝ≥0∞))
        (actW (AF F) σ (blockOne (algebraMap F E t) J) h⁻¹ (ratTup (AF F) q.1)) := by
    intro h q
    simp only [f]
    rw [mul_inv_rev, hmul, hrq']
  unfold cntI
  simp only [← hrew]
  exact key
end GlobalTheory.CompanionTheory.SW.Aniso
