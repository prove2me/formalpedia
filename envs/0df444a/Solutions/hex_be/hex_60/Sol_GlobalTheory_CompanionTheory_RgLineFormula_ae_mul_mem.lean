-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgLineFormula.ae_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:03:33.090153+00:00
-- url     : https://prove2.me/submissions/2c284af5-ae06-4093-9b79-5b3cdb28b576

import Mathlib
import Definitions.hex_2c.hex_76.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_Fub2
import Definitions.hex_9e.hex_26.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_InitialStatement
import Definitions.hex_e8.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HaarExistence
import Definitions.hex_08.hex_39.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LineFormulaOfFubiniAndParabolic
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open MeasureTheory Matrix
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgLineFormula
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.N.S CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS GlobalTheory.FlagMeas Formalism.MainNotions.S
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
namespace GlobalTheory.CompanionTheory.RgLineFormula
theorem _root_.solution (Q : Subgroup G) (hQ : MeasurableSet (Q : Set G)) (ν : Measure Q) (μN μM : Measure G) [SFinite μN]
    [SFinite μM] (S : Set G) (δ : G → ℝ≥0∞) (hδ : Measurable δ) (hδ0 : ∀ m ∈ S, δ m ≠ 0) (hS : ∀ᵐ m ∂μM, m ∈ S)
    (c : ℝ≥0∞) (hc0 : c ≠ 0)
    (hc : ∀ F : G → ℝ≥0∞, Measurable F →
      ∫⁻ x, F x ∂(ν.map Subtype.val) = c * ∫⁻ u, ∫⁻ m, δ m * F (u * m) ∂μM ∂μN) :
    ∀ᵐ u ∂μN, ∀ᵐ m ∂μM, u * m ∈ Q := by
  have hF : Measurable ((Q : Set G)ᶜ.indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hQ.compl
  have h := hc _ hF
  have hL : ∫⁻ x, (Q : Set G)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) x ∂(ν.map Subtype.val) = 0 := by
    rw [lintegral_indicator_const hQ.compl, Measure.map_apply measurable_subtype_coe hQ.compl, one_mul]
    have he : (Subtype.val ⁻¹' ((Q : Set G)ᶜ) : Set Q) = ∅ := by
      ext x
      simp
    rw [he, measure_empty]
  rw [hL] at h
  have h2 : ∫⁻ u, ∫⁻ m, δ m * (Q : Set G)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (u * m) ∂μM ∂μN = 0 := by
    rcases mul_eq_zero.mp h.symm with h0 | h0
    · exact absurd h0 hc0
    · exact h0
  have hmeas : Measurable fun u : G => ∫⁻ m, δ m * (Q : Set G)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (u * m) ∂μM :=
    Measurable.lintegral_prod_right
      (f := fun (u m : G) => δ m * (Q : Set G)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (u * m))
      ((hδ.comp measurable_snd).mul (hF.comp (measurable_fst.mul measurable_snd)))
  have h3 := (lintegral_eq_zero_iff' hmeas.aemeasurable).mp h2
  filter_upwards [h3] with u hu
  have hu' : ∫⁻ m, δ m * (Q : Set G)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (u * m) ∂μM = 0 := hu
  have hm : Measurable fun m : G => δ m * (Q : Set G)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (u * m) :=
    hδ.mul (hF.comp (measurable_const_mul u))
  have h4 := (lintegral_eq_zero_iff' hm.aemeasurable).mp hu'
  filter_upwards [h4, hS] with m hm0 hmS
  have hm0' : δ m * (Q : Set G)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (u * m) = 0 := hm0
  by_contra hnot
  have hind : (Q : Set G)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (u * m) = 1 :=
    Set.indicator_of_mem (show u * m ∈ (Q : Set G)ᶜ from hnot) _
  rw [hind, mul_one] at hm0'
  exact hδ0 m hmS hm0'
end GlobalTheory.CompanionTheory.RgLineFormula
