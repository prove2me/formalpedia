-- Prove2me | solution 1 for AvramDividend.Classical.avram_wave7_07_original_signed_predictable_negative_taylor_product_integrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-02T20:14:25.461825+00:00
-- url     : https://prove2.me/submissions/8f10aba5-7638-4d2b-b36c-8b05724390d7

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_a9.hex_27.Thm_AvramDividend_Classical_levy_negative_jump_measure_sFinite
import Theorems.hex_0e.hex_06.Thm_AvramDividend_Classical_avram_wave5_03b_actual_ruin_stopped_full_negative_C2_taylor_predictable_L1_L2
import Theorems.hex_70.hex_cc.Thm_AvramDividend_Classical_avram_wave7_07_original_stopped_C2_joint_predictable_thinning_finite_energy

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Filter Set Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

/-- Source-predictable marked negative Taylor correction is product Bochner
integrable under every finite true predictable clock and signed unit weight. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (w : ℝ → ℝ) (C u v δ : ℝ)
    (hw : ContDiffOn ℝ 2 w (Ioo 0 C))
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y : ℝ, y < 0 → w y = 0)
    (hu : 0 < u) (hδ : 0 < δ) (hδone : δ ≤ 1)
    (huv : u + δ < v) (hv : v < C)
    (μ : @Measure (ℝ≥0 × Ω) (𝓕.rightCont.predictable))
    (hμ : μ Set.univ < ⊤)
    (S : Set ((ℝ≥0 × Ω) × ℝ))
    (hS : MeasurableSet[(𝓕.rightCont.predictable).prod
      (inferInstance : MeasurableSpace ℝ)] S)
    (a : ℝ≥0 × Ω → ℝ)
    (ham : Measurable[𝓕.rightCont.predictable] a)
    (ha : ∀ p, |a p| ≤ 1) :
    let Y : ℝ≥0 × Ω → ℝ := fun p => Function.leftLim
      (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1
    let H : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if Y p.1 ∈ Icc (u + δ) v then
        w (Y p.1 + p.2) - w (Y p.1) else 0) -
      (if -1 < p.2 then
        p.2 * (if Y p.1 ∈ Icc (u + δ) v then deriv w (Y p.1) else 0)
        else 0)
    let HS : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if (p.1.1 : ℝ≥0∞) ≤ ruinTime X x D p.1.2 then (1 : ℝ) else 0) * H p
    Integrable (fun r : ((ℝ≥0 × Ω) × ℝ) => (S.indicator (fun r => a r.1 * HS r)) r) (letI : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.rightCont.predictable
      μ.prod (X.ν.restrict (Iio (0 : ℝ)))) := by
  classical
  intro Y H HS
  letI : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.rightCont.predictable
  letI : MeasurableSpace ((ℝ≥0 × Ω) × ℝ) :=
    (𝓕.rightCont.predictable).prod (inferInstance : MeasurableSpace ℝ)
  letI : IsFiniteMeasure μ := ⟨hμ⟩
  letI : SFinite (X.ν.restrict (Iio (0 : ℝ))) :=
    levy_negative_jump_measure_sFinite X
  let F : ((ℝ≥0 × Ω) × ℝ) → ℝ :=
    fun r => (S.indicator (fun r => a r.1 * HS r)) r
  have hBase :=
    avram_wave5_03b_actual_ruin_stopped_full_negative_C2_taylor_predictable_L1_L2
      X x D hD w C u v δ hw hw_cont hw_neg hu hδ hδone huv hv μ hμ
  have hThin :=
    avram_wave7_07_original_stopped_C2_joint_predictable_thinning_finite_energy
      X x D hD w C u v δ hw hw_cont hw_neg hu hδ hδone huv hv μ hμ S hS
  have hMeasA : Measurable[(𝓕.rightCont.predictable).prod
      (inferInstance : MeasurableSpace ℝ)]
      (fun r : ((ℝ≥0 × Ω) × ℝ) => a r.1) :=
    ham.comp measurable_fst
  have hMeasF : Measurable[(𝓕.rightCont.predictable).prod
      (inferInstance : MeasurableSpace ℝ)] F :=
    (hMeasA.mul hBase.1).indicator hS
  have hAbsBound (p : ℝ≥0 × Ω) (z : ℝ) :
      |F (p,z)| ≤ |(S.indicator HS) (p,z)| := by
    by_cases hs : (p,z) ∈ S
    · simp only [F, Set.indicator_of_mem hs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (ha p)
    · simp [F, Set.indicator_of_notMem hs]
  have hL1 : (∫⁻ r : ((ℝ≥0 × Ω) × ℝ),
      ENNReal.ofReal (|F r|)
        ∂(μ.prod (X.ν.restrict (Iio (0 : ℝ))))) < ⊤ := by
    calc
      (∫⁻ r : ((ℝ≥0 × Ω) × ℝ),
          ENNReal.ofReal (|F r|)
          ∂(μ.prod (X.ν.restrict (Iio (0 : ℝ))))) =
        ∫⁻ p : ℝ≥0 × Ω, ∫⁻ z : ℝ,
          ENNReal.ofReal (|F (p,z)|)
          ∂(X.ν.restrict (Iio (0 : ℝ))) ∂μ := by
            exact MeasureTheory.lintegral_prod _ (by fun_prop)
      _ ≤ ∫⁻ p : ℝ≥0 × Ω, ∫⁻ z in Iio (0 : ℝ),
          ENNReal.ofReal (|(S.indicator HS) (p,z)|) ∂X.ν ∂μ := by
            apply lintegral_mono
            intro p
            apply lintegral_mono
            intro z
            exact ENNReal.ofReal_le_ofReal (hAbsBound p z)
      _ < ⊤ := hThin.2.1
  have hMeasAbs : AEStronglyMeasurable (fun r => |F r|)
      (μ.prod (X.ν.restrict (Iio (0 : ℝ)))) :=
    hMeasF.abs.aestronglyMeasurable
  have hAbsInt : Integrable (fun r => |F r|)
      (μ.prod (X.ν.restrict (Iio (0 : ℝ)))) :=
    (lintegral_ofReal_ne_top_iff_integrable hMeasAbs
      (Filter.Eventually.of_forall (fun r => abs_nonneg (F r)))).mp
      (ne_of_lt hL1)
  have hFInt : Integrable F
      (μ.prod (X.ν.restrict (Iio (0 : ℝ)))) :=
    (integrable_norm_iff hMeasF.aestronglyMeasurable).mp
      (by simpa only [Real.norm_eq_abs] using hAbsInt)
  exact hFInt
