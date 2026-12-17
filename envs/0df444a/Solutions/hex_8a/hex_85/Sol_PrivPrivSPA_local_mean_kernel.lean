-- Prove2me | solution 1 for PrivPrivSPA.local_mean_kernel
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:32:43.367173+00:00
-- url     : https://prove2.me/submissions/3370aa50-4e01-415e-9b6d-fd5309829452

import Mathlib
open MeasureTheory ProbabilityTheory
open scoped ENNReal
theorem solution {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (g : X → ℝ) (hg : Measurable g) (hb : ∀ᵐ x ∂μ, g x ∈ Set.Icc 0 1)
    (m : ℝ) (hm : ∫ x, g x ∂μ = m)
    (u : Y → ℝ) (hu : Measurable u) (hub : ∀ s, |u s| ≤ 1/2)
    (hmean : ∫ s, u s ∂ν = 0) :
    ∃ K : Kernel Y X, IsMarkovKernel K ∧ K ∘ₘ ν = μ ∧
      ∀ s, (μ ≪ K s ∧ K s ≪ μ) ∧
        ∫ x, g x ∂K s = m + u s * (∫ x, (g x - m) * g x ∂μ) := by
  let w (s : Y) (x : X) := 1 + u s * (g x - m)
  have hw : Measurable (Function.uncurry w) := measurable_const.add ((hu.comp measurable_fst).mul
    ((hg.comp measurable_snd).sub measurable_const))
  have hgi : Integrable g μ := (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable
    (hb.mono fun x h => (Real.norm_of_nonneg h.1).trans_le h.2)
  have hui : Integrable u ν := (integrable_const (1/2:ℝ)).mono' hu.aestronglyMeasurable (.of_forall hub)
  have hm0 : 0 ≤ m := hm ▸ integral_nonneg_of_ae (hb.mono fun x h => h.1)
  have hm1 : m ≤ 1 := by
    have H := integral_mono_ae hgi (integrable_const (μ := μ) (1:ℝ)) (hb.mono fun x h => h.2)
    simpa [hm] using H
  have hwpos (s) : ∀ᵐ x ∂μ, 0 < w s x := by
    filter_upwards [hb] with x hx
    have H : |g x - m| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hh := mul_le_mul (hub s) H (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at hh
    dsimp [w]
    linarith [(abs_le.mp (hh.trans_eq (mul_one _))).1]
  have hwi (s) : Integrable (w s) μ := (integrable_const _).add ((hgi.sub (integrable_const _)).const_mul _)
  have hmass (s) : ∫ x, w s x ∂μ = 1 := by
    have hi : Integrable (fun x => u s * (g x - m)) μ := (hgi.sub (integrable_const _)).const_mul _
    dsimp only [w]
    rw [integral_add (integrable_const _) hi,integral_const_mul,integral_sub hgi (integrable_const _)]
    simp [hm]
  let K := (Kernel.const Y μ).withDensity (fun s x => ENNReal.ofReal (w s x))
  have hK (s) : K s = μ.withDensity (fun x => ENNReal.ofReal (w s x)) :=
    Kernel.withDensity_apply _ hw.ennreal_ofReal s
  have hMark : IsMarkovKernel K := by
    constructor
    intro s
    constructor
    rw [hK,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hwi s) ((hwpos s).mono fun _ h => h.le),hmass]
    simp
  refine ⟨K,hMark,?_,?_⟩
  · ext t ht
    rw [Measure.bind_apply ht K.aemeasurable]
    simp_rw [hK,withDensity_apply _ ht]
    rw [lintegral_lintegral_swap hw.ennreal_ofReal.aemeasurable]
    have hcol : ∀ᵐ x ∂μ, ∫⁻ s, ENNReal.ofReal (w s x) ∂ν = 1 := by
      filter_upwards [hb] with x hx
      have H (s) : 0 ≤ w s x := by
        have H' : |g x - m| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
        have hh := mul_le_mul (hub s) H' (abs_nonneg _) (by norm_num)
        rw [← abs_mul,mul_one] at hh
        dsimp [w]
        linarith [(abs_le.mp hh).1]
      rw [← ofReal_integral_eq_lintegral_ofReal (f := fun s => w s x) ((integrable_const _).add (hui.mul_const _)) (.of_forall H)]
      simp [w,integral_add (integrable_const _) (hui.mul_const _),integral_mul_const,hmean]
    calc
      _ = ∫⁻ _ in t, (1:ℝ≥0∞) ∂μ := lintegral_congr_ae (ae_restrict_of_ae hcol)
      _ = _ := by simp [ht]
  · intro s
    rw [hK]
    have hmeas := (hw.of_uncurry_left (x := s)).ennreal_ofReal
    refine ⟨⟨withDensity_absolutelyContinuous' hmeas.aemeasurable ?_,withDensity_absolutelyContinuous _ _⟩,?_⟩
    · filter_upwards [hwpos s] with x hx
      exact (ENNReal.ofReal_pos.mpr hx).ne'
    rw [integral_withDensity_eq_integral_toReal_smul hmeas (.of_forall fun x => ENNReal.ofReal_lt_top)]
    have hi : Integrable (fun x => (g x - m) * g x) μ := by
      apply (integrable_const (1:ℝ)).mono' ((hg.sub measurable_const).mul hg).aestronglyMeasurable
      filter_upwards [hb] with x hx
      change |(g x - m) * g x| ≤ 1
      rw [abs_mul,abs_of_nonneg hx.1]
      exact mul_le_one₀ (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩) hx.1 hx.2
    calc
      _ = ∫ x, g x + u s * ((g x - m) * g x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hwpos s] with x hx
        rw [ENNReal.toReal_ofReal hx.le,smul_eq_mul]
        dsimp [w]
        ring
      _ = _ := by rw [integral_add hgi (hi.const_mul _),integral_const_mul,hm]
