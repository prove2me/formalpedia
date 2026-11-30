-- Prove2me | solution 1 for GlobalTheory.FlagBase.LeviInt.covol_leviGroup_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:14:28.731133+00:00
-- url     : https://prove2.me/submissions/0e6d44f8-6f7f-4620-86f2-e3ab0c5ccbb5

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_9d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomain
import Definitions.hex_9b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryLatticeStabilizerDetRoot
import Definitions.hex_cb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralRpowNegChangeOfVariable
import Definitions.hex_6f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeWithDensityDetNormSqStatement
import Definitions.hex_19.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagLeviRealPlacesProductMeasureStatement
import Definitions.hex_92.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamentalStatement
import Definitions.hex_75.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorIntegralModIntegralPointsLe
import Theorems.hex_01.hex_81.Thm_GlobalTheory_FlagBase_LeviInt_lintegral_pi_comp
import Theorems.hex_3a.hex_c6.Thm_GlobalTheory_FlagBase_LeviInt_one_mem_latGroup
import Theorems.hex_23.hex_ed.Thm_GlobalTheory_FlagBase_LeviInt_covol_latGroup_ne_zero
import Theorems.hex_d1.hex_ef.Thm_GlobalTheory_FlagBase_LeviInt_le_mul_covol
import Theorems.hex_f6.hex_fe.Thm_GlobalTheory_FlagBase_LeviInt_measurable_detNorm
import Theorems.hex_93.hex_bf.Thm_GlobalTheory_FlagBase_LeviInt_sigmaFinite_haarGL
import Theorems.hex_f2.hex_07.Thm_GlobalTheory_FlagBase_LeviInt_exists_dom
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c5.hex_28.Thm_Formalism_REAL_isClosedEmbeddingMatrix
import Theorems.hex_b6.hex_8b.Thm_GlobalTheory_DetSlab_measurable_detNorm
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_5d.hex_9b.Thm_GlobalTheory_LatDom_measurable_detNorm
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_1b.hex_a4.Thm_GlobalTheory_LeviIso_SublevelLe_mono
import Theorems.hex_1a.hex_7c.Thm_GlobalTheory_T_flagLevi_realPlaces_product_measure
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open GlobalTheory GlobalTheory.FlagBase GlobalTheory.FlagBase.LeviInt
namespace GlobalTheory.FlagBase.LeviInt
theorem _root_.solution : ∀ (I I₀ : AutInst) (e : I₀.E ≃+* I.E) (xf : I.Gf) (a : ℕ) (j : Fin a → ℕ) (S : Fin (a + 1) → Submodule (𝓞 I.E) (Fin I.n → I.E)) (Λ : ∀ i, Submodule (𝓞 I.E) (Fin (j i) → I.E)) (x₀ : I₀.Gf) (T T' : ∀ i, Matrix (Fin I.n) (Fin (j i)) I.E) (T₀ : Matrix (Fin I.n) (Fin I₀.n) I.E), (∀ i, 1 ≤ j i) → IsAdapted I I₀ e xf j S Λ x₀ T T' T₀ → ∀ (μM : ∀ v, Measure (Formalism.REAL.UJ (I.ε v))) [∀ v, SigmaFinite (μM v)] (c₀ : InfinitePlace I₀.F → ℝ), (∀ v, IsGaugeSub (flagM (I.ε v) (flagAt I S v)) ((I.n - 2 * ∑ i, j i) ^ 2 + 2 * ∑ i, j i ^ 2) (μM v)) → IsGaugeAll I₀ c₀ → ∀ F : (Fin a → ℝ) → ENNReal, Measurable F → covol (leviGroup I xf S) ((Measure.pi μM).withDensity fun m => F (sizesAt I xf S m)) {m | ∀ v, m v ∈ flagM (I.ε v) (flagAt I S v)} ≤ (∏ i, ENNReal.ofReal (2 ^ (I.f * j i ^ 2)) * slabVol I.E (j i) (Λ i)) * (ENNReal.ofReal (∏ v, c₀ v) * covol (latGroup I₀ x₀) (Measure.pi fun v => Formalism.REAL.muG (I₀.ε v)) Set.univ) * ∫⁻ τ in {τ : Fin a → ℝ | ∀ i, 0 < τ i}, F τ * ENNReal.ofReal (∏ i, 2 * (I.f : ℝ) * j i / τ i) := by
  intro I I₀ e xf a j S Λ x₀ T T' T₀ hj hA μM _ c₀ hM hc₀ F hF
  have hPol : ∀ (n : ℕ) (ε : Fin n → Bool), PolishSpace (Formalism.REAL.UJ ε) := fun n ε => by
    haveI : PolishSpace (Matrix (Fin n) (Fin n) ℂ) :=
      inferInstanceAs (PolishSpace (Fin n → Fin n → ℂ))
    exact (Formalism.REAL.isClosedEmbeddingMatrix n ε).1.polishSpace
  have hSB : ∀ i, StandardBorelSpace (MatInf I.E (j i)) := fun i =>
    inferInstanceAs (StandardBorelSpace (InfinitePlace I.E → Fin (j i) → Fin (j i) → ℂ))
  haveI : ∀ i, SigmaFinite (haarGL I.E (j i)) := fun i => sigmaFinite_haarGL
  have hE : IsTotallyComplex I.E := I.cm.cmUnram.1
  have hfpos : (0 : ℝ) < I.f := by
    unfold AutInst.f
    exact Nat.cast_pos.2 Module.finrank_pos
  have hNpos : ∀ i, (0 : ℝ) < 2 * (I.f : ℝ) * j i := fun i =>
    mul_pos (mul_pos two_pos hfpos) (Nat.cast_pos.2 (by have := hj i; omega))
  obtain ⟨Θ, κ, hΘm, hκ, hΘA, hΘγ, hΘsz, hΘinj, hΘint⟩ :=
    GlobalTheory.T.flagLevi_realPlaces_product_measure I I₀ e xf a j S Λ x₀ T T' T₀ hj hA μM c₀ hM hc₀
  choose D hDm hDpos hDcov hDint using fun i =>
    exists_dom hE (hj i) (hA.2.2.1 i) (hNpos i) (hκ i)
  refine le_trans (le_mul_covol (latGroup I₀ x₀) (Measure.pi fun v => Formalism.REAL.muG (I₀.ε v))
      (one_mem_latGroup I₀ x₀) (covol_latGroup_ne_zero I₀ x₀) _
      ((∏ i, ENNReal.ofReal (2 ^ (I.f * j i ^ 2)) * slabVol I.E (j i) (Λ i)) *
        ENNReal.ofReal (∏ v, c₀ v) *
        ∫⁻ τ in {τ : Fin a → ℝ | ∀ i, 0 < τ i}, F τ * ENNReal.ofReal (∏ i, 2 * (I.f : ℝ) * j i / τ i))
      fun D₀ hD₀m hD₀cov => ?_) (le_of_eq (by ring))

  have hPosm : MeasurableSet {z₁ : ∀ i, MatInf I.E (j i) | ∀ i, 0 < detNorm I.E (j i) (z₁ i)} := by
    have : {z₁ : ∀ i, MatInf I.E (j i) | ∀ i, 0 < detNorm I.E (j i) (z₁ i)} =
        Set.univ.pi fun i => {g | 0 < detNorm I.E (j i) g} := by
      ext z; simp
    rw [this]
    exact MeasurableSet.univ_pi fun i => measurableSet_lt measurable_const measurable_detNorm
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Measure ((∀ i, MatInf I.E (j i)) × I₀.Ginf),
      ρ = ((Measure.pi fun i => haarGL I.E (j i)).restrict
        {z₁ | ∀ i, 0 < detNorm I.E (j i) (z₁ i)}).prod (Measure.pi fun v => Formalism.REAL.muG (I₀.ε v)) :=
    ⟨_, rfl⟩
  have hmeas : Measure.pi μM = ((∏ i, ENNReal.ofReal (2 ^ (I.f * j i ^ 2))) *
      ENNReal.ofReal (∏ v, c₀ v)) • Measure.map Θ ρ := by
    ext S hS
    rw [Measure.smul_apply, Measure.map_apply hΘm hS, smul_eq_mul]
    have h1 := hΘint (S.indicator 1) (measurable_one.indicator hS)
    rw [lintegral_indicator_one hS] at h1
    rw [h1]
    congr 1
    rw [← lintegral_indicator_one (hΘm hS), hρ,
      lintegral_prod _ ((measurable_one.indicator (hΘm hS)).aemeasurable)]
    refine lintegral_congr fun z₁ => lintegral_congr fun z₂ => ?_
    rfl
  obtain ⟨C, hC⟩ : ∃ C : ENNReal, C = (∏ i, ENNReal.ofReal (2 ^ (I.f * j i ^ 2))) *
      ENNReal.ofReal (∏ v, c₀ v) := ⟨_, rfl⟩
  rw [← hC] at hmeas
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : (∀ i, MatInf I.E (j i)) → ENNReal, ∀ z₁, ψ z₁ =
      F (fun i => (detNorm I.E (j i) (z₁ i) / κ i) ^ (-(1 / (2 * (I.f : ℝ) * j i)))) :=
    ⟨_, fun _ => rfl⟩
  have hψ : Measurable ψ := by
    have hψf : ψ = fun z₁ => F (fun i => (detNorm I.E (j i) (z₁ i) / κ i) ^ (-(1 / (2 * (I.f : ℝ) * j i)))) :=
      funext hψdef
    rw [hψf]
    exact hF.comp (measurable_pi_lambda _ fun i =>
      ((measurable_detNorm.comp (measurable_pi_apply i)).div_const _).pow_const _)
  have hBoxm : MeasurableSet ((Set.univ.pi D) ×ˢ D₀) := (MeasurableSet.univ_pi hDm).prod hD₀m
  have hBoxpos : ∀ z ∈ (Set.univ.pi D) ×ˢ D₀, ∀ i, 0 < detNorm I.E (j i) (z.1 i) :=
    fun z hz i => hDpos i (hz.1 i (Set.mem_univ i))
  have hDDm : MeasurableSet (Θ '' ((Set.univ.pi D) ×ˢ D₀)) :=
    hBoxm.image_of_measurable_injOn hΘm fun z hz z' hz' h =>
      hΘinj z z' (hBoxpos z hz) (hBoxpos z' hz') h
  have hcov : ∀ m ∈ {m : I.Ginf | ∀ v, m v ∈ flagM (I.ε v) (flagAt I S v)},
      ∃ γ ∈ leviGroup I xf S, γ * m ∈ Θ '' ((Set.univ.pi D) ×ˢ D₀) := by
    intro m hm
    obtain ⟨z', hz'pos, rfl⟩ := (hΘA m).1 hm
    choose g hg hgD using fun i => hDcov i (z'.1 i) (hz'pos i)
    obtain ⟨δ, hδ, hδD⟩ := hD₀cov z'.2 (Set.mem_univ _)
    obtain ⟨γ, hγ, hγeq⟩ := hΘγ (g, δ) z' hg hδ hz'pos
    exact ⟨γ, hγ, (fun i => g i * z'.1 i, δ * z'.2), ⟨fun i _ => hgD i, hδD⟩, hγeq.symm⟩
  have hin : ∀ z₁, ∫⁻ z₂, ((Set.univ.pi D) ×ˢ D₀).indicator (fun z => ψ z.1) (z₁, z₂)
      ∂(Measure.pi fun v => Formalism.REAL.muG (I₀.ε v)) =
      (Set.univ.pi D).indicator ψ z₁ * (Measure.pi fun v => Formalism.REAL.muG (I₀.ε v)) D₀ := by
    intro z₁
    by_cases h : z₁ ∈ Set.univ.pi D
    · rw [Set.indicator_of_mem h, ← lintegral_indicator_const hD₀m]
      refine lintegral_congr fun z₂ => ?_
      by_cases h2 : z₂ ∈ D₀
      · rw [Set.indicator_of_mem (Set.mk_mem_prod h h2), Set.indicator_of_mem h2]
      · rw [Set.indicator_of_notMem (fun hh => h2 hh.2), Set.indicator_of_notMem h2]
    · rw [Set.indicator_of_notMem h, zero_mul]
      exact (lintegral_congr fun z₂ => Set.indicator_of_notMem (fun hh => h hh.1) _).trans lintegral_zero
  have hset : {τ : Fin a → ℝ | ∀ i, 0 < τ i} = Set.univ.pi fun _ => Set.Ioi 0 := by
    ext τ; simp
  have hsetm : MeasurableSet {τ : Fin a → ℝ | ∀ i, 0 < τ i} := by
    rw [hset]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  have hpi : Measure.pi (fun _ : Fin a => (volume : Measure ℝ).restrict (Set.Ioi 0)) =
      (volume : Measure (Fin a → ℝ)).restrict {τ | ∀ i, 0 < τ i} := by
    rw [hset, volume_pi, Measure.restrict_pi_pi]
  calc covol (leviGroup I xf S) ((Measure.pi μM).withDensity fun m => F (sizesAt I xf S m))
        {m | ∀ v, m v ∈ flagM (I.ε v) (flagAt I S v)}
      ≤ ((Measure.pi μM).withDensity fun m => F (sizesAt I xf S m)) (Θ '' ((Set.univ.pi D) ×ˢ D₀)) := by
        unfold covol
        exact iInf_le_of_le _ (iInf_le_of_le hDDm (iInf_le _ hcov))
    _ = ∫⁻ m, (Θ '' ((Set.univ.pi D) ×ˢ D₀)).indicator (fun m => F (sizesAt I xf S m)) m
          ∂Measure.pi μM := by
        rw [withDensity_apply _ hDDm, lintegral_indicator hDDm]
    _ ≤ C * ∫⁻ z, ((Set.univ.pi D) ×ˢ D₀).indicator (fun z => ψ z.1) z ∂ρ := by
        rw [hmeas, lintegral_smul_measure, smul_eq_mul]
        have hle : ∫⁻ m, (Θ '' ((Set.univ.pi D) ×ˢ D₀)).indicator (fun m => F (sizesAt I xf S m)) m
            ∂Measure.map Θ ρ ≤ ∫⁻ z, ((Set.univ.pi D) ×ˢ D₀).indicator (fun z => ψ z.1) z ∂ρ := by
          refine le_trans (lintegral_map_le _ Θ) (lintegral_mono_ae ?_)
          have hae : ∀ᵐ z ∂ρ, ∀ i, 0 < detNorm I.E (j i) (z.1 i) := by
            rw [hρ]
            exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
              (ae_restrict_mem hPosm)
          filter_upwards [hae] with z hz
          by_cases hzD : Θ z ∈ Θ '' ((Set.univ.pi D) ×ˢ D₀)
          · obtain ⟨z'', hz'', hzz⟩ := hzD
            have hzeq : z'' = z := hΘinj z'' z (hBoxpos z'' hz'') hz hzz
            subst hzeq
            rw [Set.indicator_of_mem (Set.mem_image_of_mem Θ hz''), Set.indicator_of_mem hz'', hψdef]
            exact le_of_eq (congrArg F (funext fun i => hΘsz z'' hz i))
          · rw [Set.indicator_of_notMem hzD]
            exact zero_le'
        exact mul_le_mul' le_rfl hle
    _ ≤ C * ((∫⁻ z₁, (Set.univ.pi D).indicator ψ z₁ ∂(Measure.pi fun i => haarGL I.E (j i))) *
          (Measure.pi fun v => Formalism.REAL.muG (I₀.ε v)) D₀) := by
        refine mul_le_mul' le_rfl ?_
        have hprod : ∫⁻ z, ((Set.univ.pi D) ×ˢ D₀).indicator (fun z => ψ z.1) z
            ∂(((Measure.pi fun i => haarGL I.E (j i)).restrict {z₁ | ∀ i, 0 < detNorm I.E (j i) (z₁ i)}).prod
              (Measure.pi fun v => Formalism.REAL.muG (I₀.ε v))) =
            ∫⁻ z₁ in {z₁ | ∀ i, 0 < detNorm I.E (j i) (z₁ i)}, ∫⁻ z₂, ((Set.univ.pi D) ×ˢ D₀).indicator
              (fun z => ψ z.1) (z₁, z₂) ∂(Measure.pi fun v => Formalism.REAL.muG (I₀.ε v))
              ∂(Measure.pi fun i => haarGL I.E (j i)) :=
          lintegral_prod _ ((hψ.comp measurable_fst).indicator hBoxm).aemeasurable
        rw [hρ, hprod, lintegral_congr hin, lintegral_mul_const _ (hψ.indicator (MeasurableSet.univ_pi hDm))]
        exact mul_le_mul' (setLIntegral_le_lintegral _ _) le_rfl
    _ ≤ C * ((∏ i, slabVol I.E (j i) (Λ i)) *
          (∫⁻ τ in {τ : Fin a → ℝ | ∀ i, 0 < τ i}, F τ * ENNReal.ofReal (∏ i, 2 * (I.f : ℝ) * j i / τ i)) *
          (Measure.pi fun v => Formalism.REAL.muG (I₀.ε v)) D₀) := by
        refine mul_le_mul' le_rfl (mul_le_mul' ?_ le_rfl)
        rw [lintegral_indicator (MeasurableSet.univ_pi hDm), Measure.restrict_pi_pi]
        refine (lintegral_congr fun z => hψdef z).trans_le ?_
        refine (lintegral_pi_comp (volume.restrict (Set.Ioi 0)) a (fun i => MatInf I.E (j i))
          (fun i => (haarGL I.E (j i)).restrict (D i))
          (fun i x => (detNorm I.E (j i) x / κ i) ^ (-(1 / (2 * (I.f : ℝ) * j i))))
          (fun i t => ENNReal.ofReal (2 * (I.f : ℝ) * j i / t)) (fun i => slabVol I.E (j i) (Λ i))
          (fun i => (measurable_detNorm.div_const _).pow_const _)
          (fun i => (measurable_const.div measurable_id).ennreal_ofReal)
          (fun i G hG => hDint i G hG) F hF).trans_le (mul_le_mul' le_rfl ?_)
        rw [hpi]
        refine lintegral_mono_ae ((ae_restrict_mem hsetm).mono fun τ hτ => le_of_eq ?_)
        rw [ENNReal.ofReal_prod_of_nonneg fun i _ => (div_pos (hNpos i) (hτ i)).le]
    _ = _ := by
        rw [hC, Finset.prod_mul_distrib]
        ring
end GlobalTheory.FlagBase.LeviInt
