-- Prove2me | solution 1 for UpperTheory.Esk.UpperHalfPlaneCoordinates.meas_pres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:35:22.639553+00:00
-- url     : https://prove2.me/submissions/083eaf8a-6a61-42e5-9dc4-a582fa9efd2b

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_e5.hex_52.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_UpperHalfPlaneCoordinatesProof
import Theorems.hex_97.hex_d1.Thm_P2M_UpperTheory_Esk_UpperHalfPlaneCoordinates_cont___06104be5de52
import Theorems.hex_2b.hex_90.Thm_UpperTheory_Esk_UpperHalfPlaneCoordinates_key
import Theorems.hex_67.hex_ea.Thm_UpperTheory_Esk_UpperHalfPlaneCoordinates_vol_eq
import Theorems.hex_02.hex_66.Thm_UpperTheory_Esk_UpperHalfPlaneCoordinates_hS
import Theorems.hex_e0.hex_fe.Thm_UpperTheory_Esk_UpperHalfPlaneCoordinates_cont_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.UpperHalfPlaneCoordinates
namespace UpperTheory.Esk.UpperHalfPlaneCoordinates
theorem _root_.solution : MeasurePreserving (fun p : ℝ × {y : ℝ // y ≠ 0} => pt p.1 p.2.1 p.2.2)
    ((volume : Measure ℝ).prod ((Measure.comap Subtype.val volume).withDensity
      fun y => ENNReal.ofReal (1 / |y.1|))) volume := by
  have hemb : MeasurableEmbedding (Subtype.val : P → ℂ) := MeasurableEmbedding.subtype_coe hS
  have hY : MeasurableSet {y : ℝ | y ≠ 0} := (measurableSet_singleton 0).compl
  have hembY : MeasurableEmbedding (Subtype.val : {y : ℝ // y ≠ 0} → ℝ) := MeasurableEmbedding.subtype_coe hY
  have : SigmaFinite (Measure.comap (Subtype.val : {y : ℝ // y ≠ 0} → ℝ) volume) :=
    SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (by rw [hembY.map_comap]; infer_instance)
  refine ⟨cont_pt.measurable, ?_⟩
  ext s hs
  set G : ℂ → ℝ≥0∞ := (Subtype.val '' s).indicator 1 with hGdef
  have hGm : Measurable G := measurable_one.indicator (hemb.measurableSet_image.2 hs)
  have hGv : ∀ z : P, G z.1 = s.indicator 1 z := by
    intro z
    have hz : z.1 ∈ Subtype.val '' s ↔ z ∈ s :=
      ⟨fun ⟨w, hw, e⟩ => (Subtype.ext e : w = z) ▸ hw, fun h => ⟨z, h, rfl⟩⟩
    rw [hGdef]
    by_cases h : z ∈ s
    · rw [Set.indicator_of_mem (hz.2 h), Set.indicator_of_mem h]; rfl
    · rw [Set.indicator_of_notMem (mt hz.1 h), Set.indicator_of_notMem h]
  rw [Measure.map_apply cont_pt.measurable hs, ← lintegral_indicator_one (cont_pt.measurable hs)]
  have e1 : ∀ p : ℝ × {y : ℝ // y ≠ 0},
      ((fun p : ℝ × {y : ℝ // y ≠ 0} => pt p.1 p.2.1 p.2.2) ⁻¹' s).indicator 1 p = G (Ψ p.1 p.2.1) := by
    intro p
    rw [show Ψ p.1 p.2.1 = (pt p.1 p.2.1 p.2.2).1 from rfl, hGv]
    rfl
  simp_rw [e1]
  have hGΨ : Measurable (fun p : ℝ × {y : ℝ // y ≠ 0} => G (Ψ p.1 p.2.1)) :=
    hGm.comp (cont_Ψ.comp (Continuous.prodMk continuous_fst
      (continuous_subtype_val.comp continuous_snd))).measurable
  rw [lintegral_prod _ hGΨ.aemeasurable]
  have e2 : ∀ x : ℝ, ∫⁻ y, G (Ψ x y.1) ∂((Measure.comap Subtype.val volume).withDensity
      fun y : {y : ℝ // y ≠ 0} => ENNReal.ofReal (1 / |y.1|))
      = ∫⁻ y, ENNReal.ofReal (1 / |y|) * G (Ψ x y) := by
    intro x
    have hd : Measurable (fun y : {y : ℝ // y ≠ 0} => ENNReal.ofReal (1 / |y.1|)) :=
      (by fun_prop : Measurable (fun y : ℝ => ENNReal.ofReal (1 / |y|))).comp measurable_subtype_coe
    have hg : Measurable (fun y : {y : ℝ // y ≠ 0} => G (Ψ x y.1)) :=
      hGm.comp (cont_Ψ.comp (Continuous.prodMk continuous_const continuous_subtype_val)).measurable
    rw [lintegral_withDensity_eq_lintegral_mul _ hd hg]
    have := lintegral_subtype_comap (μ := (volume : Measure ℝ)) hY
      (fun y => ENNReal.ofReal (1 / |y|) * G (Ψ x y))
    rw [show ({y : ℝ | y ≠ 0} : Set ℝ) = {0}ᶜ from rfl, restrict_compl_singleton] at this
    exact this
  simp_rw [e2]
  rw [key G hGm]
  have hv : (volume : Measure P) s = ∫⁻ z : P, ENNReal.ofReal (1 / z.1.im ^ 2) * G z.1 ∂ν0 := by
    rw [vol_eq, withDensity_apply _ hs, ← lintegral_indicator hs]
    congr 1; funext z
    rw [hGv]; by_cases h : z ∈ s <;> simp [Set.indicator, h]
  have hv2 : ∫⁻ z : P, ENNReal.ofReal (1 / z.1.im ^ 2) * G z.1 ∂ν0
      = ∫⁻ z in {z : ℂ | z.im ≠ 0}, ENNReal.ofReal (1 / z.im ^ 2) * G z :=
    lintegral_subtype_comap hS (fun z => ENNReal.ofReal (1 / z.im ^ 2) * G z)
  rw [hv, hv2, ← lintegral_indicator hS]
  congr 1; funext z
  by_cases h : z.im ≠ 0
  · simp [Set.indicator, h]
  · simp [Set.indicator, not_not.1 h]
end UpperTheory.Esk.UpperHalfPlaneCoordinates
