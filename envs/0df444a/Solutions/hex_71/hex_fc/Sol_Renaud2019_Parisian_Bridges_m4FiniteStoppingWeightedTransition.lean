-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4FiniteStoppingWeightedTransition
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:48:11.118575+00:00
-- url     : https://prove2.me/submissions/3000dad1-e01d-45e4-804c-ac087efbc5ec

import Theorems.hex_89.hex_ed.Thm_Renaud2019_Parisian_Bridges_m4FiniteStoppingPathProductLaw
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.Stopping

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- Arbitrary stopped-history weights and states can be retained during
the conditional one-step continuation, so this is not a deterministic
restart of the control itself. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (s : Ω → ℝ≥0)
    (hS : IsStoppingTime 𝓕 (fun ω => (s ω : WithTop ℝ≥0)))
    (d : Ω → ℝ≥0∞) (hd : Measurable[hS.measurableSpace] d)
    {E : Type*} [MeasurableSpace E] (Z : Ω → E) (hZ : Measurable[hS.measurableSpace] Z)
    (G : E × (ℝ≥0 → ℝ) → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ ω, d ω * G (Z ω,fun u => L.X (s ω + u) ω - L.X (s ω) ω) ∂P) =
      ∫⁻ ω, d ω * (∫⁻ ξ, G (Z ω,fun u => L.X u ξ) ∂P) ∂P := by
  letI : IsProbabilityMeasure P := L.isProbability
  let X (ω : Ω) : ℝ≥0 → ℝ := fun u => L.X u ω
  let Y (ω : Ω) : ℝ≥0 → ℝ := fun u => L.X (s ω + u) ω - L.X (s ω) ω
  let W (ω : Ω) := (d ω,Z ω)
  let H (z : (ℝ≥0∞ × E) × (ℝ≥0 → ℝ)) := z.1.1 * G (z.1.2,z.2)
  have hs : Measurable s := by
    have H : Measurable (fun ω => (s ω : ℝ≥0∞)) := hS.measurable.mono hS.measurableSpace_le le_rfl
    simpa only [ENNReal.toNNReal_coe] using H.ennreal_toNNReal
  have hx : Measurable X := measurable_pi_lambda _ fun u => (L.adapted u).mono (𝓕.le _) le_rfl
  have hXm : Measurable (Function.uncurry L.X) := chat04_levy_joint_time_state_measurable L
  have hy : Measurable Y := measurable_pi_lambda _ fun u =>
    (hXm.comp ((hs.add_const u).prodMk measurable_id)).sub (hXm.comp (hs.prodMk measurable_id))
  have hW : Measurable W := (hd.prodMk hZ).mono hS.measurableSpace_le le_rfl
  have hH : Measurable H := measurable_fst.fst.mul (hG.comp (measurable_fst.snd.prodMk measurable_snd))
  have hProd := Bridges.m4FiniteStoppingPathProductLaw L s hS W (hd.prodMk hZ)
  letI : IsProbabilityMeasure (P.map X) := Measure.isProbabilityMeasure_map hx.aemeasurable
  letI : IsProbabilityMeasure (P.map W) := Measure.isProbabilityMeasure_map hW.aemeasurable
  calc
    _ = ∫⁻ z, H z ∂P.map (fun ω => (W ω,Y ω)) := (lintegral_map hH (hW.prodMk hy)).symm
    _ = ∫⁻ z, H z ∂(P.map W).prod (P.map X) := by rw [hProd]
    _ = ∫⁻ w, ∫⁻ f, w.1 * G (w.2,f) ∂P.map X ∂P.map W := lintegral_prod _ hH.aemeasurable
    _ = ∫⁻ ω, ∫⁻ f, d ω * G (Z ω,f) ∂P.map X ∂P := lintegral_map hH.lintegral_prod_right' hW
    _ = _ := by
      apply lintegral_congr
      intro ω
      have hM : Measurable (fun f => G (Z ω,f)) := hG.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_const_mul _ hM,lintegral_map hM hx]
