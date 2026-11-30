-- Prove2me | solution 1 for GlobalTheory.UnfoldPartial.unfold_of_nonopen_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:32:38.442685+00:00
-- url     : https://prove2.me/submissions/54aee592-2161-4367-919c-efb337e8a424

import Mathlib
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
import Definitions.hex_f0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolValueAtIntegralOfExpansion
import Definitions.hex_6d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableTsumComplex
import Theorems.hex_51.hex_77.Thm_GlobalTheory_UnfoldPartial_measurable_tsum_complex
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_93.hex_d2.Thm_GlobalTheory_DefDoubling_integral_tsum_eq
import Theorems.hex_44.hex_7e.Thm_GlobalTheory_DefDoubling_lintegral_tsum_eq
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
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
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
attribute [local simp] GlobalTheory.Doubling.flatSec_self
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
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.UnfoldPartial
open Filter Set GlobalTheory.Eis GlobalTheory.AutomorphicL2Unitary GlobalTheory.DefDoubling
open scoped ENNReal
namespace GlobalTheory.UnfoldPartial
theorem _root_.solution {G G₂ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] (i : G × G →* G₂) (P Γ₂ : Subgroup G₂)
    (Γ : Subgroup G) [Countable Γ] (μ : Measure G) [μ.IsMulLeftInvariant] (𝓕 : Set G) (Φ : G₂ → ℂ) (f w c : G → ℂ)
    (hi : Continuous i) (h𝓕 : IsFundamentalDomain Γ 𝓕 μ) (hΦ : LeftInv (P ⊓ Γ₂) Φ) (hΦc : Continuous Φ)
    (hΓ : ∀ δ ∈ Γ, i (1, δ) ∈ Γ₂) (hP : ∀ δ δ' : G, i (1, δ) * (i (1, δ'))⁻¹ ∈ P → δ = δ')
    (hconv : ∀ g, CosetConv P Γ₂ Φ g) (hf : Continuous f) (hfΓ : ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x)
    (hwc : Continuous w) (hw : ∀ x y, w (x * y) = w x * w y) (hwΓ : ∀ γ ∈ Γ, w γ = 1) (hw1 : ∀ x, ‖w x‖ = 1)
    (hlaw : ∀ h y, Φ (i (h, h) * y) = c h * Φ y) (hcw : ∀ h, c h * w h = 1) (h : G)
    (hfin : ∫⁻ x in 𝓕, ‖f x‖ₑ * ∑' q, ‖term P Γ₂ Φ (i (h, x)) q‖ₑ ∂μ ≠ ⊤)
    (hnon : ∫ x in 𝓕, f x * (∑' q : {q : Cosets P Γ₂ // ¬ ∃ δ ∈ Γ, ((q.out : Γ₂) : G₂) * (i (1, δ))⁻¹ ∈ P},
      term P Γ₂ Φ (i (h, x)) q.1) * w x ∂μ = 0) :
    ∫ x in 𝓕, f x * (cosetSum P Γ₂ Φ (i (h, x)) * w x) ∂μ = ∫ g, Φ (i (1, g)) * w g * f (h * g) ∂μ := by
  classical
  set O : Set (Cosets P Γ₂) := {q | ∃ δ ∈ Γ, ((q.out : Γ₂) : G₂) * (i (1, δ))⁻¹ ∈ P} with hO
  let r : Γ → Γ₂ := fun δ => ⟨i (1, δ), hΓ δ δ.2⟩
  have hmem : ∀ δ : Γ, mk (P.subgroupOf Γ₂) (r δ) ∈ O := fun δ => by
    obtain ⟨γ, hγ⟩ := mk_eq_iff.1 (Quotient.out_eq (mk (P.subgroupOf Γ₂) (r δ)))
    have h2 : ((γ : Γ₂) : G₂) * (((mk (P.subgroupOf Γ₂) (r δ)).out : Γ₂) : G₂) = i (1, δ) :=
      congrArg Subtype.val hγ
    refine ⟨δ, δ.2, ?_⟩
    rw [← h2, mul_inv_rev, mul_inv_cancel_left]
    exact P.inv_mem (Subgroup.mem_subgroupOf.1 γ.2)
  let e : Γ → O := fun δ => ⟨mk (P.subgroupOf Γ₂) (r δ), hmem δ⟩
  have he : Function.Bijective e := by
    constructor
    · intro δ δ' hδ
      have h1 : mk (P.subgroupOf Γ₂) (r δ) = mk (P.subgroupOf Γ₂) (r δ') := congrArg Subtype.val hδ
      obtain ⟨γ, hγ⟩ := mk_eq_iff.1 h1
      have h2 : ((γ : Γ₂) : G₂) * i (1, δ) = i (1, δ') := congrArg Subtype.val hγ
      apply Subtype.ext
      apply hP
      rw [← h2, mul_inv_rev, mul_inv_cancel_left]
      exact P.inv_mem (Subgroup.mem_subgroupOf.1 γ.2)
    · rintro ⟨q, δ, hδ, hq⟩
      refine ⟨⟨δ, hδ⟩, Subtype.ext ?_⟩
      exact (mk_eq_iff.2 ⟨⟨q.out * (r ⟨δ, hδ⟩)⁻¹, Subgroup.mem_subgroupOf.2 hq⟩, inv_mul_cancel_right _ _⟩).trans
        (Quotient.out_eq q)
  have hterm : ∀ x (δ : Γ), term P Γ₂ Φ (i (h, x)) (e δ).1 = Φ (i (h, δ * x)) := fun x δ => by
    show term P Γ₂ Φ (i (h, x)) (mk _ (r δ)) = _
    rw [term_mk hΦ]
    show Φ (i (1, δ) * i (h, x)) = _
    rw [← map_mul, Prod.mk_mul_mk, one_mul]
  have hopen : ∀ x, ∑' q : O, term P Γ₂ Φ (i (h, x)) q = ∑' δ : Γ, Φ (i (h, δ * x)) := fun x => by
    rw [← (Equiv.ofBijective e he).tsum_eq]
    exact tsum_congr fun δ => hterm x δ
  have hsplit : ∀ x, cosetSum P Γ₂ Φ (i (h, x)) = ∑' δ : Γ, Φ (i (h, δ * x)) +
      ∑' q : {q : Cosets P Γ₂ // ¬ ∃ δ ∈ Γ, ((q.out : Γ₂) : G₂) * (i (1, δ))⁻¹ ∈ P},
        term P Γ₂ Φ (i (h, x)) q.1 := fun x => by
    rw [← hopen x]; exact ((hconv _).of_norm.tsum_subtype_add_tsum_subtype_compl O).symm
  set F : G → ℂ := fun x => f x * Φ (i (h, x)) * w x with hF
  have hic : ∀ y : G, Continuous fun x : G => i (y, x) := fun y => hi.comp (continuous_const.prodMk continuous_id)
  have hFc : Continuous F := (hf.mul (hΦc.comp (hic h))).mul hwc
  have hw1e : ∀ x, ‖w x‖ₑ = 1 := fun x => by rw [← ofReal_norm_eq_enorm, hw1, ENNReal.ofReal_one]
  have hFδ : ∀ x (δ : Γ), F (δ * x) = f x * Φ (i (h, δ * x)) * w x := fun x δ => by
    simp only [hF, hfΓ _ δ.2, hw, hwΓ _ δ.2, one_mul]
  have hFi : Integrable F μ := by
    refine ⟨hFc.aestronglyMeasurable, ?_⟩
    show ∫⁻ x, ‖F x‖ₑ ∂μ < ⊤
    rw [← lintegral_tsum_eq h𝓕 hFc.measurable.enorm.aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) (lt_top_iff_ne_top.2 hfin)
    simp only [hFδ, enorm_mul, hw1e, mul_one]
    rw [ENNReal.tsum_mul_left]
    refine mul_le_mul' le_rfl ?_
    calc ∑' δ : Γ, ‖Φ (i (h, δ * x))‖ₑ = ∑' δ : Γ, ‖term P Γ₂ Φ (i (h, x)) (e δ).1‖ₑ :=
          tsum_congr fun δ => by rw [hterm]
      _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective (Subtype.val_injective.comp he.1) _
  have hopenF : ∀ x, ∑' δ : Γ, F (δ * x) = f x * (∑' δ : Γ, Φ (i (h, δ * x))) * w x := fun x => by
    rw [tsum_congr (hFδ x), tsum_mul_right, tsum_mul_left]
  set C : G → ℂ := fun x => f x * (∑' q : {q : Cosets P Γ₂ // ¬ ∃ δ ∈ Γ, ((q.out : Γ₂) : G₂) * (i (1, δ))⁻¹ ∈ P},
      term P Γ₂ Φ (i (h, x)) q.1) * w x with hC
  have hNm : Measurable fun x => ∑' q : {q : Cosets P Γ₂ // ¬ ∃ δ ∈ Γ, ((q.out : Γ₂) : G₂) * (i (1, δ))⁻¹ ∈ P},
      term P Γ₂ Φ (i (h, x)) q.1 :=
    measurable_tsum_complex (fun q => hΦc.comp (continuous_const.mul (hic h)))
      fun x => (hconv (i (h, x))).subtype Oᶜ
  have hCi : IntegrableOn C 𝓕 μ := by
    refine ⟨((hf.measurable.mul hNm).mul hwc.measurable).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) (lt_top_iff_ne_top.2 hfin)
    rw [hC]
    simp only [enorm_mul, hw1e, mul_one]
    exact mul_le_mul' le_rfl (enorm_tsum_le_tsum_enorm.trans
      (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _))
  obtain ⟨h1, h2⟩ := integral_tsum_eq h𝓕 hFi
  have hA : ∀ x, f x * (cosetSum P Γ₂ Φ (i (h, x)) * w x) = ∑' δ : Γ, F (δ * x) + C x := fun x => by
    rw [hsplit x, hopenF x, hC]; ring
  simp_rw [hA]
  rw [integral_add h1 hCi, h2, hnon, add_zero, ← integral_mul_left_eq_self F h]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  have : i (h, h * g) = i (h, h) * i (1, g) := by rw [← map_mul, Prod.mk_mul_mk, mul_one]
  simp only [hF, this, hlaw, hw]
  linear_combination (f (h * g) * Φ (i (1, g)) * w g) * hcw h
end GlobalTheory.UnfoldPartial
