-- Prove2me | solution 1 for GlobalTheory.IwaInt.exists_measure_of_linear_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:52:22.462827+00:00
-- url     : https://prove2.me/submissions/df429ac5-f47f-4bee-bf22-4e979d3a7131

import Mathlib
import Definitions.hex_64.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InstSecondCountableSub
import Definitions.hex_31.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralEquivariantLeftInvariant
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
open MeasureTheory Matrix GlobalTheory.Dec GlobalTheory.IwaInt
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.IwaInt
open Formalism.REAL
namespace GlobalTheory.IwaInt
theorem _root_.solution : ∀ (Γ ι : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [MeasurableSpace Γ] [BorelSpace Γ] [Fintype ι]
    (c : Γ → (ι → ℝ)) (L R : Γ → ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))), Topology.IsOpenEmbedding c →
    (∀ x y, c (x * y) = L x (c y)) → (∀ x y, c (x * y) = R y (c x)) →
    L 1 = LinearMap.id → R 1 = LinearMap.id →
    (∀ x y, L (x * y) = L x ∘ₗ L y) → (∀ x y, R (x * y) = R y ∘ₗ R x) →
    Continuous (fun x => LinearMap.det (L x)) →
    ∃ μ : Measure Γ, SigmaFinite μ ∧ μ ≠ 0 ∧ μ.IsMulLeftInvariant ∧
      ∀ b, μ = ENNReal.ofReal |LinearMap.det (R b) / LinearMap.det (L b)| • Measure.map (fun x => x * b) μ := by
  intro Γ ι _ _ _ _ _ _ c L R hc hL hR hL1 hR1 hLm hRm hcont
  have hme : MeasurableEmbedding c := hc.measurableEmbedding
  set ν : Measure Γ := Measure.comap c volume with hν
  have hdL : ∀ x y, LinearMap.det (L (x * y)) = LinearMap.det (L x) * LinearMap.det (L y) := fun x y => by
    rw [hLm, LinearMap.det_comp]
  have hL0 : ∀ x, LinearMap.det (L x) ≠ 0 := fun x h => by
    have := hdL x x⁻¹
    rw [mul_inv_cancel, hL1, h] at this
    simp at this
  have hR0 : ∀ x, LinearMap.det (R x) ≠ 0 := fun x h => by
    have := congrArg LinearMap.det (hRm x x⁻¹)
    rw [mul_inv_cancel, hR1, LinearMap.det_comp, h] at this
    simp at this
  have hgen : ∀ (g g' : Γ → Γ) (T T' : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)), Measurable g → LinearMap.det T ≠ 0 →
      (∀ x, c (g x) = T (c x)) → (∀ x, c (g' x) = T' (c x)) → (∀ v, T' (T v) = v) →
      Measure.map g ν = ENNReal.ofReal |(LinearMap.det T)⁻¹| • ν := by
    intro g g' T T' hg hT h1 h2 h3
    ext s hs
    have hset : c '' (g ⁻¹' s) = T ⁻¹' (c '' s) := by
      ext v
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨g w, hw, h1 w⟩
      · rintro ⟨z, hz, hv⟩
        have e : c (g' z) = v := by rw [h2, hv, h3]
        refine ⟨g' z, ?_, e⟩
        have : g (g' z) = z := hc.injective (by rw [h1, e, hv])
        simpa [this] using hz
    rw [Measure.map_apply hg hs, Measure.smul_apply, hν, hme.comap_apply, hme.comap_apply, hset,
      ← Measure.map_apply T.continuous_of_finiteDimensional.measurable (hme.measurableSet_image.2 hs),
      Real.map_linearMap_volume_pi_eq_smul_volume_pi hT, Measure.smul_apply]
  have hleft : ∀ a, Measure.map (fun x => a * x) ν = ENNReal.ofReal |(LinearMap.det (L a))⁻¹| • ν := fun a =>
    hgen _ (fun x => a⁻¹ * x) (L a) (L a⁻¹) (measurable_const_mul a) (hL0 a) (hL a) (hL a⁻¹) fun v => by
      rw [← LinearMap.comp_apply, ← hLm, inv_mul_cancel, hL1]; rfl
  have hright : ∀ a, Measure.map (fun x => x * a) ν = ENNReal.ofReal |(LinearMap.det (R a))⁻¹| • ν := fun a =>
    hgen _ (fun x => x * a⁻¹) (R a) (R a⁻¹) (measurable_mul_const a) (hR0 a) (fun x => hR x a)
      (fun x => hR x a⁻¹) fun v => by
      rw [← LinearMap.comp_apply, ← hRm, mul_inv_cancel, hR1]; rfl
  set w : Γ → ENNReal := fun x => ENNReal.ofReal |(LinearMap.det (L x))⁻¹| with hw
  have hwm : Measurable w := (hcont.measurable.inv.abs).ennreal_ofReal
  have hσ : SigmaFinite ν := SigmaFinite.of_map ν hme.measurable.aemeasurable (by
    rw [hν, hme.map_comap]; infer_instance)
  have hν0 : ν ≠ 0 := by
    intro h
    have h1 : ν Set.univ = 0 := by rw [h]; rfl
    rw [hν, hme.comap_apply, Set.image_univ] at h1
    exact (hc.isOpen_range.measure_pos volume (Set.range_nonempty c)).ne' h1

  have hsub : ∀ (g : Γ → Γ) (a : Γ) (r : ℝ), Measurable g → Measure.map g ν = ENNReal.ofReal |r⁻¹| • ν →
      (∀ x, LinearMap.det (L (g x)) = LinearMap.det (L a) * LinearMap.det (L x)) →
      Measure.map g (ν.withDensity w) = ENNReal.ofReal |LinearMap.det (L a) / r| • ν.withDensity w := by
    intro g a r hg h1 h2
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have hwx : ∀ x, w x = ENNReal.ofReal |LinearMap.det (L a)| * w (g x) := fun x => by
      simp only [hw]
      rw [← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, h2, mul_inv, ← mul_assoc, mul_inv_cancel₀ (hL0 a), one_mul]
    rw [lintegral_map hf hg, lintegral_withDensity_eq_lintegral_mul _ hwm (g := fun x => f (g x)) (hf.comp hg),
      lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hwm hf]
    calc ∫⁻ x, (w * fun x => f (g x)) x ∂ν
        = ∫⁻ x, ENNReal.ofReal |LinearMap.det (L a)| * (w * f) (g x) ∂ν := by
          refine lintegral_congr fun x => ?_
          simp only [Pi.mul_apply]
          rw [hwx x, mul_assoc]
      _ = ENNReal.ofReal |LinearMap.det (L a)| * ∫⁻ x, (w * f) x ∂(Measure.map g ν) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_map (hwm.mul hf) hg]
      _ = _ := by
          rw [h1, lintegral_smul_measure, smul_eq_mul, smul_eq_mul, ← mul_assoc,
            ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, div_eq_mul_inv]
  refine ⟨ν.withDensity w, SigmaFinite.withDensity_of_ne_top' fun x => ENNReal.ofReal_ne_top, ?_, ⟨fun a => ?_⟩,
    fun b => ?_⟩
  · intro h
    have := withDensity_absolutelyContinuous' (μ := ν) hwm.aemeasurable
      (Filter.Eventually.of_forall fun x => (ENNReal.ofReal_pos.2 (abs_pos.2 (inv_ne_zero (hL0 x)))).ne')
    rw [h] at this
    exact hν0 (Measure.absolutelyContinuous_zero_iff.1 this)
  · rw [hsub _ a _ (measurable_const_mul a) (hleft a) (hdL a), div_self (hL0 a)]
    simp
  · rw [hsub _ b _ (measurable_mul_const b) (hright b) (fun x => by rw [hdL, mul_comm]), smul_smul,
      ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, div_mul_div_cancel₀ (hL0 b), div_self (hR0 b)]
    simp
end GlobalTheory.IwaInt
