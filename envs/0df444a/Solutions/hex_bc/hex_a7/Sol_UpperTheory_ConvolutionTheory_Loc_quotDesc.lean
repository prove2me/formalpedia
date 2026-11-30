-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Loc.quotDesc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:56:41.850136+00:00
-- url     : https://prove2.me/submissions/6fa51589-6d02-4886-b8fa-effee601eb81

import Definitions.hex_28.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_Match
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBruhatFunctionOfClosedEmbedding
import Definitions.hex_42.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_QuotDesc
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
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
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_7b.hex_32.Thm_GlobalTheory_exists_bruhat_function_closedEmbedding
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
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


section
open MeasureTheory ValuativeRel GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets PositivityTheory.Rg.Tf.Loc UpperTheory.ConvolutionTheory.Loc
open scoped ENNReal NNReal Pointwise
namespace UpperTheory.ConvolutionTheory.Loc
section Meas
variable {G T : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [Group T] [MeasurableSpace T] [MeasurableInv T] {i : T →* G}
  {μG : Measure G} [μG.IsMulLeftInvariant] [SFinite μG] {μT : Measure T} [SFinite μT] [μT.IsInvInvariant]
private theorem swap_fibre (hi : Measurable i) {F a b : G → ℝ≥0∞} (hF : Measurable F) (ha : Measurable a) (hb : Measurable b)
    (hFT : ∀ t g, F (i t * g) = F g) :
    ∫⁻ g, F g * a g * ∫⁻ t, b (i t * g) ∂μT ∂μG = ∫⁻ g, F g * b g * ∫⁻ t, a (i t * g) ∂μT ∂μG := by
  have e1 : ∫⁻ g, F g * a g * ∫⁻ t, b (i t * g) ∂μT ∂μG = ∫⁻ t, ∫⁻ g, F g * a g * b (i t * g) ∂μG ∂μT := by
    rw [lintegral_lintegral_swap (by fun_prop)]
    refine lintegral_congr fun g => ?_
    rw [lintegral_const_mul _ (by fun_prop)]
  have e2 : ∀ t : T, ∫⁻ g, F g * a g * b (i t * g) ∂μG = ∫⁻ g, F g * b g * a (i t⁻¹ * g) ∂μG := by
    intro t
    rw [← lintegral_mul_left_eq_self _ (i t⁻¹)]
    refine lintegral_congr fun g => ?_
    rw [hFT, map_inv, mul_inv_cancel_left]
    ring
  rw [e1, lintegral_congr e2, lintegral_lintegral_swap (by fun_prop)]
  refine lintegral_congr fun g => ?_
  rw [lintegral_const_mul _ (by fun_prop), lintegral_inv_eq_self (fun t : T => a (i t * g))]
omit [MeasurableInv G] [MeasurableInv T] [SFinite μT] [μT.IsInvInvariant] in

private theorem norm_toNNReal (hi : Measurable i) {ρ : G → ℝ≥0∞} (hρ : Measurable ρ) (h1 : ∀ g, ∫⁻ t, ρ (i t * g) ∂μT = 1) (g : G) :
    ∫⁻ t, ((ρ (i t * g)).toNNReal : ℝ≥0∞) ∂μT = 1 := by
  rw [← h1 g]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_lt_top (f := fun t => ρ (i t * g)) (μ := μT) (by fun_prop) (by rw [h1]; exact ENNReal.one_ne_top)] with t ht
  exact ENNReal.coe_toNNReal ht.ne
variable {H : Type} [Group H] [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableInv H] {μH : Measure H} [μH.IsMulLeftInvariant] [SFinite μH]
private theorem lintegral_desc {j : H →* G} (hj : Measurable j) {ι : T →* H} (hι : Measurable ι) {K : Subgroup G}
    (hK : MeasurableSet (K : Set G)) {ρ : G → ℝ≥0∞} (hρ : Measurable ρ) (h1 : ∀ g, ∫⁻ t, ρ (j (ι t) * g) ∂μT = 1)
    {ρ' : H → ℝ≥0∞} (hρ' : Measurable ρ') (h1' : ∀ h, ∫⁻ t, ρ' (ι t * h) ∂μT = 1)
    {F : G → ℝ≥0∞} (hF : Measurable F) (hFT : ∀ t g, F (j (ι t) * g) = F g) (hs : ∀ g, F g ≠ 0 → ∃ h, ∃ κ ∈ K, g = j h * κ) :
    μH (K.comap j) * ∫⁻ g, ρ g * F g ∂μG = ∫⁻ h, ρ' h * ∫⁻ κ in (K : Set G), F (j h * κ) ∂μG ∂μH := by
  set e : G → ℝ≥0∞ := (K : Set G).indicator 1 with he
  have hem : Measurable e := measurable_one.indicator hK
  set b : G → ℝ≥0∞ := fun g => ∫⁻ h, ρ' h * e ((j h)⁻¹ * g) ∂μH with hb
  have hbm : Measurable b := Measurable.lintegral_prod_left (by fun_prop)
  have e1 : ∫⁻ h, ρ' h * ∫⁻ κ in (K : Set G), F (j h * κ) ∂μG ∂μH = ∫⁻ g, F g * b g ∂μG := by
    have : ∀ h, ρ' h * ∫⁻ κ in (K : Set G), F (j h * κ) ∂μG = ∫⁻ g, F g * (ρ' h * e ((j h)⁻¹ * g)) ∂μG := by
      intro h
      rw [← lintegral_mul_left_eq_self (μ := μG) _ (j h), ← lintegral_indicator hK, ← lintegral_const_mul _ (Measurable.indicator (by fun_prop) hK)]
      refine lintegral_congr fun g => ?_
      by_cases hg : g ∈ (K : Set G) <;> simp [he, hg, mul_comm]
    rw [lintegral_congr this, lintegral_lintegral_swap (by fun_prop)]
    refine lintegral_congr fun g => ?_
    rw [lintegral_const_mul _ (by fun_prop)]
  have e2 : ∀ h, ∀ κ ∈ K, ∫⁻ t, b (j (ι t) * (j h * κ)) ∂μT = μH (K.comap j) := by
    intro h0 κ hκ
    have : ∀ t, b (j (ι t) * (j h0 * κ)) = ∫⁻ h, ρ' (ι t * (h0 * h)) * e ((j h)⁻¹ * κ) ∂μH := by
      intro t
      simp only [hb]
      rw [← lintegral_mul_left_eq_self _ (ι t * h0)]
      refine lintegral_congr fun h => ?_
      congr 2
      · group
      · simp only [map_mul]; group
    rw [lintegral_congr this, lintegral_lintegral_swap (by fun_prop),
      ← lintegral_indicator_one (show MeasurableSet (K.comap j : Set H) from hj hK)]
    refine lintegral_congr fun h => ?_
    rw [lintegral_mul_const _ (by fun_prop), h1', one_mul]
    have : (j h)⁻¹ * κ ∈ K ↔ j h ∈ K := by rw [K.mul_mem_cancel_right hκ, K.inv_mem_iff]
    by_cases hh : j h ∈ K <;> simp [he, Set.indicator, this, hh]
  have e3 := swap_fibre (μG := μG) (μT := μT) (i := j.comp ι) (hj.comp hι) hF hρ hbm hFT
  simp only [MonoidHom.comp_apply, h1, mul_one] at e3
  rw [e1, ← e3, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun g => ?_
  by_cases hg : F g = 0
  · simp [hg]
  · obtain ⟨h, κ, hκ, rfl⟩ := hs g hg
    rw [e2 h κ hκ]; ring
private theorem integral_desc {j : H →* G} (hj : Measurable j) {ι : T →* H} (hι : Measurable ι) {K : Subgroup G}
    (hK : MeasurableSet (K : Set G)) (hc : μH (K.comap j) ≠ ∞) {ρ : G → ℝ≥0∞} (hρ : Measurable ρ) (h1 : ∀ g, ∫⁻ t, ρ (j (ι t) * g) ∂μT = 1)
    {ρ' : H → ℝ≥0∞} (hρ' : Measurable ρ') (h1' : ∀ h, ∫⁻ t, ρ' (ι t * h) ∂μT = 1)
    {Φ : G → ℂ} (hΦ : Measurable Φ) (hΦT : ∀ t g, Φ (j (ι t) * g) = Φ g) (hs : ∀ g, Φ g ≠ 0 → ∃ h, ∃ κ ∈ K, g = j h * κ)
    (hfin : ∫⁻ g, ((ρ g).toNNReal : ℝ≥0∞) * ‖Φ g‖ₑ ∂μG ≠ ∞) :
    ((μH (K.comap j)).toReal : ℂ) * ∫ g, Φ g * ((ρ g).toReal : ℂ) ∂μG =
      ∫ h, (∫ κ in (K : Set G), Φ (j h * κ) ∂μG) * ((ρ' h).toReal : ℂ) ∂μH := by
  set r : G → ℝ≥0 := fun g => (ρ g).toNNReal
  set r' : H → ℝ≥0 := fun g => (ρ' g).toNNReal
  have hr : Measurable r := hρ.ennreal_toNNReal
  have hr' : Measurable r' := hρ'.ennreal_toNNReal
  set A := μG.withDensity fun g => r g with hA
  set B := (μH.withDensity fun h => r' h).prod (μG.restrict K) with hB
  have key : ∀ F : G → ℝ≥0∞, Measurable F → (∀ t g, F (j (ι t) * g) = F g) → (∀ g, F g ≠ 0 → Φ g ≠ 0) →
      μH (K.comap j) * ∫⁻ g, F g ∂A = ∫⁻ p, F (j p.1 * p.2) ∂B := by
    intro F hF hFT hF0
    rw [hA, hB, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF, lintegral_prod _ (by fun_prop),
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (Measurable.lintegral_prod_right (by fun_prop))]
    exact lintegral_desc (ρ := fun g => r g) (ρ' := fun g => r' g) hj hι hK (by fun_prop)
      (norm_toNNReal (i := j.comp ι) (hj.comp hι) hρ h1) (by fun_prop) (norm_toNNReal hι hρ' h1') hF hFT
      fun g hg => hs g (hF0 g hg)
  have hπ : Measurable fun p : H × G => Φ (j p.1 * p.2) := by fun_prop
  have hint : Integrable (fun p : H × G => Φ (j p.1 * p.2)) B := by
    refine ⟨hπ.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, ← key (fun g => ‖Φ g‖ₑ) hΦ.enorm (fun t g => by rw [hΦT]) (fun g hg h => hg (by simp [h])), hA,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hΦ.enorm]
    exact ENNReal.mul_lt_top hc.lt_top hfin.lt_top
  have h0 : MeasurableSet ({0}ᶜ : Set ℂ) := (measurableSet_singleton 0).compl
  have hm : ((μH (K.comap j) • A).map Φ).restrict {0}ᶜ = (B.map fun p : H × G => Φ (j p.1 * p.2)).restrict {0}ᶜ := by
    refine Measure.ext_of_lintegral _ fun φ hφ => ?_
    rw [← lintegral_indicator h0, ← lintegral_indicator h0, lintegral_map (hφ.indicator h0) hΦ,
      lintegral_map (hφ.indicator h0) hπ, lintegral_smul_measure]
    exact key (fun g => ({0}ᶜ : Set ℂ).indicator φ (Φ g)) ((hφ.indicator h0).comp hΦ) (fun t g => by rw [hΦT])
      fun g hg h => hg (by simp [h])
  have h2 := congrArg (fun ν : Measure ℂ => ∫ z, z ∂ν) hm
  simp only [setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun z : ℂ => z) (s := {0}ᶜ) (by simp)] at h2
  rw [integral_map hΦ.aemeasurable measurable_id'.aestronglyMeasurable,
    integral_map hπ.aemeasurable measurable_id'.aestronglyMeasurable, integral_smul_measure, hB, integral_prod _ hint, hA,
    integral_withDensity_eq_integral_smul hr, integral_withDensity_eq_integral_smul hr'] at h2
  simp only [NNReal.smul_def, Complex.real_smul] at h2
  simp only [mul_comm (Φ _), mul_comm (∫ κ in (K : Set G), Φ (j _ * κ) ∂μG)]
  exact h2
end Meas
private theorem mass_ne_top {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T] [T2Space T]
    [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T] {i : T →* G} (hi : Continuous i)
    {μG : Measure G} [μG.IsMulLeftInvariant] [SFinite μG] [IsFiniteMeasureOnCompacts μG] {μT : Measure T} [μT.IsHaarMeasure] [μT.IsInvInvariant]
    {ρ : G → ℝ≥0∞} (hρ : Measurable ρ) (h1 : ∀ g, ∫⁻ t, ρ (i t * g) ∂μT = 1) {Φ : G → ℂ} (hΦ : Continuous Φ)
    (hΦT : ∀ t g, Φ (i t * g) = Φ g) {D : Set G} (hD : IsCompact D) (hs : ∀ g, Φ g ≠ 0 → ∃ s, ∃ d ∈ D, g = i s * d) :
    ∫⁻ g, ρ g * ‖Φ g‖ₑ ∂μG ≠ ∞ := by
  haveI : μT.IsMulRightInvariant := by rw [← Measure.inv_eq_self μT]; infer_instance
  obtain ⟨V, hV, hV1⟩ := exists_compact_mem_nhds (1 : T)
  have hC : IsCompact (i '' V * D) := (hV.image hi).mul hD
  have h := swap_fibre (μG := μG) (μT := μT) hi.measurable (F := fun g => ‖Φ g‖ₑ) hΦ.measurable.enorm hρ
    (measurable_one.indicator hC.measurableSet) (fun t g => by rw [hΦT])
  simp only [h1, mul_one] at h
  have h2 : ∫⁻ g, ‖Φ g‖ₑ * (i '' V * D).indicator 1 g ∂μG < ∞ := by
    refine lt_of_eq_of_lt ?_ (hΦ.continuousOn.integrableOn_compact (μ := μG) hC).2
    rw [← lintegral_indicator hC.measurableSet]
    refine lintegral_congr fun g => ?_
    by_cases hg : g ∈ i '' V * D <;> simp [hg]
  refine (ENNReal.lt_top_of_mul_ne_top_left (b := μT V) (ne_top_of_le_ne_top (h.trans_lt h2).ne ?_)
    (Measure.measure_pos_of_mem_nhds μT hV1).ne').ne
  rw [← lintegral_mul_const (f := fun g => ρ g * ‖Φ g‖ₑ) _ (hρ.mul hΦ.measurable.enorm)]
  refine lintegral_mono fun g => ?_
  by_cases hg : Φ g = 0
  · simp [hg]
  · obtain ⟨s, d, hd, rfl⟩ := hs g hg
    rw [mul_comm (ρ _)]
    refine mul_le_mul_right ?_ _
    rw [← lintegral_indicator_one hV.measurableSet, ← lintegral_mul_right_eq_self _ s]
    refine lintegral_mono fun t => ?_
    by_cases ht : t * s ∈ V
    · rw [Set.indicator_of_mem ht, ← mul_assoc, ← map_mul, Set.indicator_of_mem (Set.mul_mem_mul (Set.mem_image_of_mem _ ht) hd)]
      exact le_rfl
    · simp [ht]
end UpperTheory.ConvolutionTheory.Loc
end

set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets PositivityTheory.Rg.Tf.Loc UpperTheory.ConvolutionTheory.Loc
open scoped ENNReal NNReal Pointwise
namespace UpperTheory.ConvolutionTheory.Loc
theorem _root_.solution :
    ∀ (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
        [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
        [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] (j : H →* G), Topology.IsClosedEmbedding j →
      ∀ (μG : Measure G) (μH : Measure H), μG.IsHaarMeasure → μG.IsMulRightInvariant → μH.IsHaarMeasure → μH.IsMulRightInvariant →
      ∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) →
      ∀ (S : Subgroup G) (T : Subgroup H) (μS : Measure S) (μT : Measure T), IsClosed (T : Set H) → S = T.map j →
        μT.IsHaarMeasure → μT.IsInvInvariant → Measure.map (fun s : S => (s : G)) μS = Measure.map (fun t : T => j t) μT →
      ∀ Φ : G → ℂ, Continuous Φ → (∀ s ∈ S, ∀ g, Φ (s * g) = Φ g) → (∀ g, Φ g ≠ 0 → ∃ h, ∃ κ ∈ K, g = j h * κ) →
        (∃ D : Set G, IsCompact D ∧ ∀ g, Φ g ≠ 0 → ∃ s ∈ S, ∃ d ∈ D, g = s * d) →
        quotIntegral μG S μS Φ = (((μH (K.comap j)).toReal⁻¹ : ℝ) : ℂ) * quotIntegral μH T μT fun h => ∫ κ in (K : Set G), Φ (j h * κ) ∂μG := by
  intro G H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j hj μG μH _ _ _ _ K hKo hKc S T μS μT hT hS _ _ hmap Φ hΦ hΦS hs ⟨D, hD, hDs⟩
  haveI : LocallyCompactSpace T := hT.locallyCompactSpace
  haveI : SecondCountableTopology T := TopologicalSpace.Subtype.secondCountableTopology (T : Set H)
  have hjm : Measurable j := hj.continuous.measurable
  have hi : Topology.IsClosedEmbedding (j.comp T.subtype) := hj.comp hT.isClosedEmbedding_subtypeVal
  have hN : ∀ ρ : G → ℝ≥0∞, Measurable ρ → ∀ g, ∫⁻ s : S, ρ (s * g) ∂μS = ∫⁻ t : T, ρ (j t * g) ∂μT := by
    intro ρ hρ g
    rw [← lintegral_map (f := fun x => ρ (x * g)) (by fun_prop) measurable_subtype_coe, hmap,
      lintegral_map (f := fun x => ρ (x * g)) (by fun_prop) (by fun_prop)]
  have exG : ∃ ρ, IsQuotNormaliser S μS ρ := by
    obtain ⟨b, hb, h1⟩ := GlobalTheory.exists_bruhat_function_closedEmbedding G T (j.comp T.subtype) hi μT
    exact ⟨b, hb, fun g => (hN b hb g).trans (h1 g)⟩
  have exH : ∃ ρ, IsQuotNormaliser T μT ρ :=
    GlobalTheory.exists_bruhat_function_closedEmbedding H T T.subtype hT.isClosedEmbedding_subtypeVal μT
  rw [quotIntegral, quotIntegral, dif_pos exG, dif_pos exH]
  obtain ⟨hρ, h1⟩ := exG.choose_spec
  obtain ⟨hρ', h1'⟩ := exH.choose_spec
  have h1T : ∀ g, ∫⁻ t : T, exG.choose (j t * g) ∂μT = 1 := fun g => (hN _ hρ g).symm.trans (h1 g)
  have hΦT : ∀ (t : T) g, Φ (j t * g) = Φ g := fun t g => hΦS _ (hS ▸ Subgroup.mem_map_of_mem j t.2) g
  have hc : μH (K.comap j) ≠ ∞ := (hj.isCompact_preimage hKc).measure_lt_top.ne
  have hc0 : μH (K.comap j) ≠ 0 := ((hKo.preimage hj.continuous).measure_pos μH ⟨1, (K.comap j).one_mem⟩).ne'
  have hfin := mass_ne_top (μG := μG) (i := j.comp T.subtype) hi.continuous hρ h1T hΦ hΦT hD fun g hg => by
    obtain ⟨s, hsS, d, hd, rfl⟩ := hDs g hg
    obtain ⟨t, ht, rfl⟩ := (hS ▸ hsS : s ∈ T.map j)
    exact ⟨⟨t, ht⟩, d, hd, rfl⟩
  have := integral_desc (μG := μG) (μH := μH) (μT := μT) (ι := T.subtype) hjm measurable_subtype_coe hKo.measurableSet hc hρ h1T hρ' h1'
    hΦ.measurable hΦT hs (ne_top_of_le_ne_top hfin (lintegral_mono fun g => mul_le_mul_left ENNReal.coe_toNNReal_le_self _))
  have hc' : ((μH (K.comap j)).toReal : ℂ) ≠ 0 := by exact_mod_cast ENNReal.toReal_ne_zero.2 ⟨hc0, hc⟩
  rw [← this, Complex.ofReal_inv, inv_mul_cancel_left₀ hc']
end UpperTheory.ConvolutionTheory.Loc
