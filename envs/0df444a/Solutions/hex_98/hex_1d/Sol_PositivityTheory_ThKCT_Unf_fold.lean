-- Prove2me | solution 1 for PositivityTheory.ThKCT.Unf.fold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:23:55.236905+00:00
-- url     : https://prove2.me/submissions/32ae6d04-8d32-4b44-b400-4d7ce52756a7

import Definitions.hex_7d.hex_13.Def_Development_WeilBound_ThetaLifts_SmallCones_RightOfCompact
import Definitions.hex_6e.hex_76.Def_Development_WeilBound_CoreStatements_ThetaDilations_Nuabs
import Definitions.hex_62.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryRationalPointsCountableDiscreteFundDomain
import Definitions.hex_d3.hex_8d.Def_Development_WeilBound_ThetaLifts_SmallCones_UnfAbs
import Theorems.hex_44.hex_72.Thm_PositivityTheory_ThKCT_Unf_exists_cut
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open MeasureTheory Topology Set
open scoped ENNReal NNReal Pointwise
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.Unf
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {N : Type} [TopologicalSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {T : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T]
  [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]
variable {μN : Measure N} [SigmaFinite μN] [IsFiniteMeasureOnCompacts μN] {nn : N → G} {ι : H →* G} {mm : T →* G} {χ : T →* ℝ≥0}
  (ν : Measure G) [ν.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure] (μT : Measure T) [μT.IsHaarMeasure]
namespace PositivityTheory.ThKCT.Unf
theorem _root_.solution (h : Par μN nn ι mm χ) {Q ΓN : Subgroup G} [Countable Q] [DiscreteTopology Q] {Γ₁ : Subgroup H} [Countable Γ₁]
    (hN : ΓN ≤ Q) (hNn : ∀ δ ∈ ΓN, ∃ p, δ = nn p) (h₁ : ∀ γ ∈ Γ₁, ι γ ∈ Q)
    (hb : ∀ q ∈ Q, ∃! z : Γ₁ × ΓN, q = ι z.1 * z.2) {C : Set N} (hC : IsCompact C)
    (hcov : ∀ p, ∃ δ ∈ ΓN, ∃ p' ∈ C, δ * nn p = nn p') {D₁ : Set H} (hD₁ : IsFundamentalDomain Γ₁ D₁ μH) :
    ∃ a : ℝ≥0∞, a ≠ 0 ∧ a ≠ ⊤ ∧ ∀ β : G → ℝ≥0∞, Measurable β → (∀ x, ∑' q : Q, β (q.1 * x) = 1) →
      ∀ φ : G → ℝ≥0∞, Measurable φ → (∀ p g, φ (nn p * g) = φ g) → (∀ q ∈ Q, ∀ g, φ (q * g) = φ g) → ∀ y,
      ∫⁻ u, ∫⁻ p, β (nn p * ι u * y) * φ (nn p * ι u * y) ∂μN ∂μH = a * ∫⁻ u in D₁, φ (ι u * y) ∂μH := by
  have cn := h.cn.measurable
  have ci := h.ci.measurable
  haveI : Countable ΓN := (Subgroup.inclusion_injective hN).countable
  haveI : DiscreteTopology ΓN := DiscreteTopology.of_continuous_injective
    (continuous_inclusion hN) (Subgroup.inclusion_injective hN)
  obtain ⟨𝓕, f1, -, f3⟩ := exists_cut ΓN
  set l := μN.map nn with hl
  haveI : SMulInvariantMeasure ΓN G l := ⟨fun δ s hs => by
    obtain ⟨p, hp⟩ := hNn δ δ.2
    obtain ⟨L, a1, a2⟩ := h.h1 p
    have e : Measurable fun x : G => δ • x := measurable_const_mul δ.1
    rw [hl, Measure.map_apply cn (e hs), Measure.map_apply cn hs, ← a1.measure_preimage (cn hs).nullMeasurableSet]
    congr 1
    ext x
    simp only [mem_preimage, ← a2, ← hp]
    rfl⟩
  have fd := f3 l
  refine ⟨l 𝓕, fd.measure_ne_zero ?_, ne_top_of_le_ne_top (b := l (nn '' C)) ?_ ?_, fun β hβ hβ1 φ hφ i1 i2 y => ?_⟩
  · rw [hl, Ne, Measure.map_eq_zero_iff cn.aemeasurable]; exact h.ne
  · have hc := hC.image h.cn
    have : IsCompact (nn ⁻¹' (nn '' C)) := by
      have h2 := (h.emb.isCompact_preimage hc).image continuous_fst
      refine h2.of_isClosed_subset (hc.isClosed.preimage h.cn) fun p hp => ⟨(p, 1, 1), by simpa using hp, rfl⟩
    rw [hl, Measure.map_apply cn hc.measurableSet]
    exact this.measure_lt_top.ne
  · have hm := (hC.image h.cn).measurableSet
    rw [fd.measure_eq_tsum' (nn '' C)]
    have hS : MeasurableSet (⋃ δ : ΓN, δ • (nn '' C)) := MeasurableSet.iUnion fun δ => hm.const_smul δ
    have e : l 𝓕 = l (𝓕 ∩ ⋃ δ : ΓN, δ • (nn '' C)) := by
      rw [hl, Measure.map_apply cn f1, Measure.map_apply cn (f1.inter hS)]
      congr 1
      ext p
      refine ⟨fun hp => ⟨hp, ?_⟩, fun hp => hp.1⟩
      obtain ⟨δ, h1, p', h2, h3⟩ := hcov p
      exact mem_iUnion.2 ⟨⟨δ, h1⟩⁻¹, mem_smul_set_iff_inv_smul_mem.2 ⟨p', h2, by simpa using h3.symm⟩⟩
    rw [e, inter_iUnion]
    refine (measure_iUnion_le _).trans (le_of_eq ?_)
    rw [← (Equiv.inv ΓN).tsum_eq]
    refine tsum_congr fun δ => ?_
    rw [← measure_smul l δ, smul_set_inter, Equiv.inv_apply, smul_inv_smul, inter_comm]
  · let e : Γ₁ × ΓN ≃ Q := Equiv.ofBijective (fun z => ⟨ι z.1 * z.2, Q.mul_mem (h₁ _ z.1.2) (hN z.2.2)⟩)
      ⟨fun z z' hz => (hb _ (Q.mul_mem (h₁ _ z.1.2) (hN z.2.2))).unique rfl (congrArg Subtype.val hz), fun q => by
        obtain ⟨z, hz, -⟩ := hb q q.2
        exact ⟨z, Subtype.ext hz.symm⟩⟩
    have inner : ∀ x, ∑' γ : Γ₁, ∫⁻ p, β (nn p * ι γ * x) ∂μN = l 𝓕 := fun x => by
      have e1 : ∀ γ : Γ₁, ∫⁻ p, β (nn p * ι γ * x) ∂μN = ∑' δ : ΓN, ∫⁻ g in 𝓕, β (ι γ * δ * (g * x)) ∂l := fun γ => by
        obtain ⟨L, a1, a2⟩ := h.h2 γ
        rw [← a1.lintegral_comp (f := fun p => β (nn p * ι γ * x)) (by fun_prop)]
        simp only [← a2]
        rw [← lintegral_map (f := fun g => β (ι γ * g * x)) (by fun_prop) cn, ← hl, fd.lintegral_eq_tsum'']
        simp only [Subgroup.smul_def, smul_eq_mul, mul_assoc]
      simp only [e1]
      rw [← ENNReal.tsum_prod, ← lintegral_tsum fun z => Measurable.aemeasurable (by fun_prop)]
      have : ∀ g, ∑' z : Γ₁ × ΓN, β (ι z.1 * z.2 * (g * x)) = 1 := fun g => by
        rw [← hβ1 (g * x), ← e.tsum_eq]; rfl
      simp only [this, lintegral_one, Measure.restrict_apply_univ]
    have e2 : ∀ u, ∫⁻ p, β (nn p * ι u * y) * φ (nn p * ι u * y) ∂μN = (∫⁻ p, β (nn p * ι u * y) ∂μN) * φ (ι u * y) :=
      fun u => by
        simp only [mul_assoc _ (ι u), i1]
        rw [lintegral_mul_const _ (by fun_prop)]
    simp only [e2]
    rw [hD₁.lintegral_eq_tsum'', ← lintegral_tsum fun γ => Measurable.aemeasurable (by fun_prop),
      ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun u => ?_
    simp only [Subgroup.smul_def, smul_eq_mul, map_mul, mul_assoc, i2 _ (h₁ _ (Subtype.prop _))]
    rw [ENNReal.tsum_mul_right, ← inner (ι u * y)]
    simp only [mul_assoc]
end PositivityTheory.ThKCT.Unf
