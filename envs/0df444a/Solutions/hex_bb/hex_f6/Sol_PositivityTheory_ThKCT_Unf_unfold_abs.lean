-- Prove2me | solution 1 for PositivityTheory.ThKCT.Unf.unfold_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:47:07.522133+00:00
-- url     : https://prove2.me/submissions/27c7185a-58ea-4742-b236-225cc70264f4

import Definitions.hex_d3.hex_8d.Def_Development_WeilBound_ThetaLifts_SmallCones_UnfAbs
import Definitions.hex_13.hex_93.Def_Development_WeilBound_ThetaLifts_SmallCones_UnfMain
import Theorems.hex_6a.hex_e5.Thm_PositivityTheory_ThKCT_Unf_integral_eq_of
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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
import Theorems.hex_fd.hex_b1.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_unf
import Theorems.hex_44.hex_72.Thm_PositivityTheory_ThKCT_Unf_exists_cut
import Theorems.hex_98.hex_1d.Thm_PositivityTheory_ThKCT_Unf_fold
import Theorems.hex_75.hex_a1.Thm_PositivityTheory_ThKCT_Unf_haar_eq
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
  {μN : Measure N} [SigmaFinite μN] [IsFiniteMeasureOnCompacts μN] {nn : N → G} {ι : H →* G} {mm : T →* G} {χ : T →* ℝ≥0}
  (ν : Measure G) [ν.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure] (μT : Measure T) [μT.IsHaarMeasure]
namespace PositivityTheory.ThKCT.Unf
theorem _root_.solution (h : Par μN nn ι mm χ) {K : Subgroup G} (hK : IsCompact (K : Set G)) (μK : Measure K) [μK.IsHaarMeasure]
    (hG : ∀ g, ∃ p u t, ∃ k ∈ K, g = nn p * ι u * mm t * k) {Γ Q ΓN : Subgroup G} [Countable Γ] [DiscreteTopology Γ]
    (hQ : Q ≤ Γ) {Γ₁ : Subgroup H} [Countable Γ₁]
    (hN : ΓN ≤ Q) (hNn : ∀ δ ∈ ΓN, ∃ p, δ = nn p) (h₁ : ∀ γ ∈ Γ₁, ι γ ∈ Q)
    (hb : ∀ q ∈ Q, ∃! z : Γ₁ × ΓN, q = ι z.1 * z.2) {C : Set N} (hC : IsCompact C)
    (hcov : ∀ p, ∃ δ ∈ ΓN, ∃ p' ∈ C, δ * nn p = nn p') {D₁ : Set H} (hD₁ : IsFundamentalDomain Γ₁ D₁ μH)
    {D : Set G} (hD : IsFundamentalDomain Γ D ν) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (I : Type) (r : I → G), (∀ x, r x ∈ Γ) → (∀ γ ∈ Γ, ∃! x, γ * (r x)⁻¹ ∈ Q) → ∀ f : G → ℂ, Continuous f →
      (∀ p g, f (nn p * g) = f g) → (∀ q ∈ Q, ∀ g, f (q * g) = f g) →
      ∫⁻ k, ∫⁻ t, (∫⁻ u in D₁, ‖f (ι u * mm t * k.1)‖ₑ ∂μH) * χ t ∂μT ∂μK < ⊤ →
      (∀ᵐ g ∂(ν.restrict D), Summable fun x => f (r x * g)) ∧ IntegrableOn (fun g => ∑' x, f (r x * g)) D ν ∧
        ∫ g in D, ∑' x, f (r x * g) ∂ν = κ * ∫ k, ∫ t, (∫ u in D₁, f (ι u * mm t * k.1) ∂μH) * ((χ t : ℝ) : ℂ) ∂μT ∂μK := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  haveI : Countable Q := (Subgroup.inclusion_injective hQ).countable
  haveI : DiscreteTopology Q := DiscreteTopology.of_continuous_injective
    (continuous_inclusion hQ) (Subgroup.inclusion_injective hQ)
  have ci := h.ci.measurable
  have cm := h.cm.measurable
  have hχ : Measurable fun s => (χ s : ℝ≥0∞) := h.cχ.measurable.coe_nnreal_ennreal
  obtain ⟨c, c0, c1, hc⟩ := haar_eq ν μH μT h hK μK hG
  obtain ⟨a, a0, a1, ha⟩ := fold μH h hN hNn h₁ hb hC hcov hD₁
  obtain ⟨𝓖, g1, g2, g3⟩ := exists_cut Q
  have k0 : a / c ≠ 0 := (ENNReal.div_pos a0 c1).ne'
  have k1 : a / c ≠ ⊤ := ENNReal.div_ne_top a1 c0
  refine ⟨(a / c).toReal, ENNReal.toReal_pos k0 k1, fun I r hr hu f hf i1 i2 hfin => ?_⟩
  have hinj : Function.Injective fun x => (⟨r x, hr x⟩ : Γ) := fun x x' e =>
    (hu _ (hr x)).unique (by simp) (by rw [show r x = r x' from congrArg Subtype.val e]; simp)
  haveI := hinj.countable
  obtain ⟨𝓕, f1, f2⟩ := PositivityTheory.PlacePermOperatorBicommutantSpan.unf G ν Γ Q hQ D hD I r hr hu
  have key : ∀ φ : G → ℝ≥0∞, Measurable φ → (∀ p g, φ (nn p * g) = φ g) → (∀ q ∈ Q, ∀ g, φ (q * g) = φ g) →
      ∫⁻ g in D, ∑' x, φ (r x * g) ∂ν = a / c * ∫⁻ k, ∫⁻ t, (∫⁻ u in D₁, φ (ι u * mm t * k.1) ∂μH) * χ t ∂μT ∂μK :=
    fun φ hφ j1 j2 => by
      have hβ : Measurable (𝓖.indicator (1 : G → ℝ≥0∞)) := measurable_one.indicator g1
      have e1 : ∫⁻ g in 𝓖, φ g ∂ν = ∫⁻ g, 𝓖.indicator 1 g * φ g ∂ν := by
        rw [← lintegral_indicator g1]
        exact lintegral_congr fun g => by by_cases h : g ∈ 𝓖 <;> simp [h]
      have e2 := hc (fun g => 𝓖.indicator 1 g * φ g) (hβ.mul hφ)
      simp only [mul_assoc _ (mm _), ha _ hβ g2 φ hφ j1 j2, mul_assoc a] at e2
      simp only [lintegral_const_mul' _ _ a1] at e2
      rw [f2 φ hφ, f1.setLIntegral_eq (g3 ν) φ fun q x => j2 q q.2 x, e1, ENNReal.div_eq_inv_mul, mul_assoc]
      simp only [mul_assoc _ (mm _)]
      rw [← e2, ← mul_assoc, ENNReal.inv_mul_cancel c0 c1, one_mul]
  have hm := hf.measurable
  have n1 := key (fun g => ‖f g‖ₑ) hm.enorm (fun p g => by rw [i1]) fun q hq g => by rw [i2 q hq]
  have n2 : ∫⁻ g in D, ∑' x, ‖f (r x * g)‖ₑ ∂ν < ⊤ := by rw [n1]; exact ENNReal.mul_lt_top k1.lt_top hfin
  have hx : ∀ x, Measurable fun g => f (r x * g) := fun x => hm.comp (measurable_const_mul _)
  refine ⟨(ae_lt_top (Measurable.tsum fun x => (hx x).enorm) n2.ne).mono fun g hg => ?_,
    ⟨(Measurable.tsum hx).aestronglyMeasurable, (lintegral_mono fun g => enorm_tsum_le_tsum_enorm).trans_lt n2⟩, ?_⟩
  · exact Summable.of_nnnorm (ENNReal.tsum_coe_ne_top_iff_summable.1 hg.ne)
  set wd := μT.withDensity fun s => (χ s : ℝ≥0∞) with hwd
  set ρ := μK.prod (wd.prod (μH.restrict D₁)) with hρ
  have hπ : Measurable fun z : K × T × H => ι z.2.2 * mm z.2.1 * z.1.1 := by fun_prop
  have L1 : ∀ φ : G → ℝ≥0∞, Measurable φ → ∫⁻ g, φ g ∂(Measure.sum fun x => (ν.restrict D).map (r x * ·)) =
      ∫⁻ g in D, ∑' x, φ (r x * g) ∂ν := fun φ hφ => by
    rw [lintegral_sum_measure, lintegral_tsum fun x => Measurable.aemeasurable (by fun_prop)]
    exact tsum_congr fun x => lintegral_map hφ (measurable_const_mul _)
  have L2 : ∀ φ : G → ℝ≥0∞, Measurable φ → ∫⁻ z, φ (ι z.2.2 * mm z.2.1 * z.1.1) ∂ρ =
      ∫⁻ k, ∫⁻ t, (∫⁻ u in D₁, φ (ι u * mm t * k.1) ∂μH) * χ t ∂μT ∂μK := fun φ hφ => by
    rw [hρ, lintegral_prod _ (Measurable.aemeasurable (by fun_prop))]
    refine lintegral_congr fun k => ?_
    rw [lintegral_prod _ (Measurable.aemeasurable (by fun_prop)), hwd,
      lintegral_withDensity_eq_lintegral_mul _ hχ (by fun_prop)]
    exact lintegral_congr fun t => mul_comm _ _
  have I1 : Integrable f (Measure.sum fun x => (ν.restrict D).map (r x * ·)) :=
    ⟨hm.aestronglyMeasurable, (L1 _ hm.enorm).trans_lt n2⟩
  have I2 : Integrable (fun z : K × T × H => f (ι z.2.2 * mm z.2.1 * z.1.1)) ρ :=
    ⟨(hm.comp hπ).aestronglyMeasurable, (L2 _ hm.enorm).trans_lt hfin⟩
  have e := integral_eq_of (μ₁ := Measure.sum fun x => (ν.restrict D).map (r x * ·))
    (μ₂ := (a / c) • ρ.map fun z : K × T × H => ι z.2.2 * mm z.2.1 * z.1.1) hm fun ψ hψ => by
      rw [L1 (fun g => ψ (f g)) (hψ.comp hm), lintegral_smul_measure, lintegral_map (f := fun g => ψ (f g)) (hψ.comp hm) hπ,
        smul_eq_mul]
      exact (key (fun g => ψ (f g)) (hψ.comp hm) (fun p g => congrArg ψ (i1 p g)) fun q hq g => congrArg ψ (i2 q hq g)).trans
        (congrArg _ (L2 (fun g => ψ (f g)) (hψ.comp hm)).symm)
  rw [integral_sum_measure I1, integral_smul_measure, integral_map hπ.aemeasurable hm.aestronglyMeasurable, hρ,
    integral_prod _ I2] at e
  rw [integral_tsum (fun x => (hx x).aestronglyMeasurable)
    (by rw [← lintegral_tsum fun x => (hx x).enorm.aemeasurable]; exact n2.ne)]
  refine Eq.trans (tsum_congr fun x => (integral_map (measurable_const_mul _).aemeasurable hm.aestronglyMeasurable).symm)
    (e.trans ?_)
  rw [Complex.real_smul]
  congr 1
  refine integral_congr_ae (I2.prod_right_ae.mono fun k hk => ?_)
  simp only at hk ⊢
  rw [integral_prod _ hk, hwd, integral_withDensity_eq_integral_smul h.cχ.measurable]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [NNReal.smul_def, Complex.real_smul, mul_comm]
end PositivityTheory.ThKCT.Unf
