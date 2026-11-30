-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.cpt_chart_piece
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:08:23.852912+00:00
-- url     : https://prove2.me/submissions/5692704f-46c9-45ed-ace8-9cbebb420306

import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_43.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompactPartIntegralsTendsto
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
noncomputable section
open scoped ENNReal
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {T O C : Set (Fin e → ℂ)} (hT : IsOpen T) {s : (Fin e → ℂ) → X} (hs : ContinuousOn s T)
    {w : (Fin e → ℂ) → ℝ} (hO : MeasurableSet O) (hCm : MeasurableSet C) (hCT : C ⊆ T)
    (hw : ContinuousOn w C) (hw0 : ∀ y ∈ T ∩ O, w y ≤ 0)
    {G : X → ℝ} (hG : Measurable G) (hGz : ∀ y ∈ T, y ∉ O → y ∉ C → G (s y) = 0) :
    (Integrable G (((volume.restrict T).withDensity fun y => ENNReal.ofReal (w y)).map s) ↔
      IntegrableOn (fun y => G (s y) * max (w y) 0) C) ∧
    ∫ x, G x ∂(((volume.restrict T).withDensity fun y => ENNReal.ofReal (w y)).map s) =
      ∫ y in C, G (s y) * max (w y) 0 := by
  have hTm : MeasurableSet T := hT.measurableSet
  have hsm : AEMeasurable s ((volume.restrict T).withDensity fun y => ENNReal.ofReal (w y)) :=
    (hs.aemeasurable hTm).mono_ac (withDensity_absolutelyContinuous _ _)
  have hGm := hG.aestronglyMeasurable
    (μ := ((volume.restrict T).withDensity fun y => ENNReal.ofReal (w y)).map s)
  have h1 : ((volume.restrict T).withDensity fun y => ENNReal.ofReal (w y)) (T ∩ O) = 0 := by
    rw [withDensity_apply _ (hTm.inter hO)]
    refine (setLIntegral_congr_fun (g := fun _ => 0) (hTm.inter hO) ?_).trans (by simp)
    intro y hy
    exact ENNReal.ofReal_of_nonpos (hw0 y hy)
  have h2 : ((volume.restrict T).withDensity fun y => ENNReal.ofReal (w y)) Tᶜ = 0 :=
    withDensity_absolutelyContinuous _ _ (by
      rw [Measure.restrict_apply hTm.compl]; simp)
  have hae : (G ∘ s) =ᵐ[(volume.restrict T).withDensity fun y => ENNReal.ofReal (w y)]
      C.indicator (G ∘ s) := by
    have h3 := measure_union_null h1 h2
    refine measure_mono_null (fun y hy => ?_) h3
    by_contra hcon
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, not_or, not_and,
      not_not] at hcon
    have hyT : y ∈ T := hcon.2
    have hyO : y ∉ O := hcon.1 hyT
    apply hy
    by_cases hyC : y ∈ C
    · simp [Set.indicator_of_mem hyC]
    · simp [Set.indicator_of_notMem hyC, hGz y hyT hyO hyC]
  have hrest : ((volume.restrict T).withDensity fun y => ENNReal.ofReal (w y)).restrict C =
      (volume.restrict C).withDensity fun y => ENNReal.ofReal (w y) := by
    rw [restrict_withDensity hCm, Measure.restrict_restrict hCm, Set.inter_eq_left.2 hCT]
  have hwm : AEMeasurable (fun y => (w y).toNNReal) (volume.restrict C) :=
    (hw.aemeasurable hCm).real_toNNReal
  have hofR : (fun y => ENNReal.ofReal (w y)) = fun y => ((w y).toNNReal : ℝ≥0∞) := rfl
  have hsm2 : (fun y => (w y).toNNReal • (G ∘ s) y) = fun y => G (s y) * max (w y) 0 := by
    funext y
    simp [NNReal.smul_def, Real.coe_toNNReal', mul_comm]
  constructor
  · rw [integrable_map_measure hGm hsm, integrable_congr hae, integrable_indicator_iff hCm,
      IntegrableOn, hrest, hofR, integrable_withDensity_iff_integrable_smul₀ hwm, hsm2]
    rfl
  · rw [integral_map hsm hGm]
    refine Eq.trans (integral_congr_ae hae) ?_
    rw [integral_indicator hCm, hrest, hofR, integral_withDensity_eq_integral_smul₀ hwm, hsm2]
end GlobalTheory.CompanionTheory.Ar.Giv
