-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_positive_part_generator_uniform_upper
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:30:26.703302+00:00
-- url     : https://prove2.me/submissions/afa9c0f1-3d62-4104-aa3d-79fa586f4b06

import Mathlib
import Theorems.hex_0f.hex_f6.Thm_AvramDividend_Classical_levy_negative_mass_away_from_zero_finite
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
/-- Bound the positive-part generator by the finite tail intensity. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q a : ℝ) (hq : 0 ≤ q) (ha : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ, a ≤ y →
      X.GeneratorIntegrable (fun t => max 0 t) y ∧
      X.generator (fun t => max 0 t) y - q * max 0 y ≤ K := by
  let l : ℝ → ℝ := fun t => max 0 t
  let b := min a 1
  have hb : 0 < b := lt_min ha zero_lt_one
  let S := Iic (-b)
  let μ := X.ν.restrict (Iio (0:ℝ))
  have hS : MeasurableSet S := measurableSet_Iic
  have hsub : S ⊆ Iio (0:ℝ) := by
    intro z hz
    change z ≤ -b at hz
    change z < 0
    linarith
  have hμS : μ S = X.ν S := by
    dsimp [μ]
    rw [Measure.restrict_apply hS,inter_eq_left.mpr hsub]
  have hfin : μ S < ⊤ := by
    rw [hμS]
    exact levy_negative_mass_away_from_zero_finite X b hb
  letI : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hfin.ne
  let K := max X.c 0+(X.ν S).toReal
  refine ⟨K,add_nonneg (le_max_right _ _) ENNReal.toReal_nonneg,?_⟩
  intro y hy
  have hy0 := ha.trans_le hy
  have hL : l =ᶠ[𝓝 y] id := by
    filter_upwards [Ioi_mem_nhds hy0] with t ht
    exact max_eq_right ht.le
  have hd : deriv l y = 1 := by rw [hL.deriv_eq,deriv_id]
  have hd2 : iteratedDeriv 2 l y = 0 := by
    rw [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,
      hL.deriv.deriv_eq]
    simp [deriv_id]
  let J (z : ℝ) := SpectrallyNegativeLevy.generatorIntegrand l y z
  let F (z : ℝ) := S.indicator (fun _ => y+1) z
  let B (z : ℝ) := S.indicator (fun _ => (1:ℝ)) z
  have hF : Integrable F μ := (integrable_indicator_iff hS).2 (integrable_const _)
  have hB : Integrable B μ := (integrable_indicator_iff hS).2 (integrable_const _)
  have hJm : Measurable J := by
    unfold J SpectrallyNegativeLevy.generatorIntegrand
    change Measurable (fun z => max 0 (y+z) - max 0 y -
      deriv l y*z*(Ioo (-1:ℝ) 1).indicator 1 z)
    exact ((measurable_const.max (measurable_const.add measurable_id)).sub
      measurable_const).sub
        ((measurable_const.mul measurable_id).mul
          (measurable_const.indicator measurableSet_Ioo))
  have hbounds : ∀ᵐ z ∂μ, ‖J z‖ ≤ F z ∧ J z ≤ B z := by
    filter_upwards [self_mem_ae_restrict (μ := X.ν) measurableSet_Iio] with z hz
    have hz0 : z < 0 := hz
    unfold J SpectrallyNegativeLevy.generatorIntegrand
    rw [hd,show l y = y from max_eq_right hy0.le,one_mul]
    by_cases hs : z ∈ S
    · simp only [F,B,indicator_of_mem hs,Real.norm_eq_abs,l]
      by_cases h1 : z ≤ -1
      · have hn : z ∉ Ioo (-1:ℝ) 1 := fun h => (not_le_of_gt h.1) h1
        rw [indicator_of_notMem hn,mul_zero,sub_zero]
        have hh : max 0 (y+z) ≤ y := max_le hy0.le (by linarith)
        constructor
        · rw [abs_of_nonpos (sub_nonpos.mpr hh)]
          linarith [le_max_left 0 (y+z)]
        · linarith
      · have hm : z ∈ Ioo (-1:ℝ) 1 := ⟨lt_of_not_ge h1,by linarith⟩
        rw [indicator_of_mem hm]
        simp only [Pi.one_apply,mul_one]
        have hmax : max 0 (y+z) ≤ y := max_le hy0.le (by linarith)
        have hn : 0 ≤ max 0 (y+z)-y-z := by linarith [le_max_right 0 (y+z)]
        rw [abs_of_nonneg hn]
        constructor <;> linarith
    · have hzB : -b < z := lt_of_not_ge hs
      have hb1 : b ≤ 1 := min_le_right _ _
      have hba : b ≤ a := min_le_left _ _
      have hm : z ∈ Ioo (-1:ℝ) 1 := ⟨by linarith,by linarith⟩
      have hp : 0 ≤ y+z := by linarith
      simp [F,B,indicator_of_notMem hs,indicator_of_mem hm,l,max_eq_right hp]
  have hJ : Integrable J μ :=
    hF.mono' hJm.aestronglyMeasurable (hbounds.mono fun _ h => h.1)
  have hInt := integral_mono_ae hJ hB (hbounds.mono fun _ h => h.2)
  have hBint : (∫ z, B z ∂μ) = (X.ν S).toReal := by
    dsimp [B]
    rw [integral_indicator hS,setIntegral_const,smul_eq_mul,mul_one,measureReal_def,hμS]
  rw [hBint] at hInt
  refine ⟨hJ,?_⟩
  change X.generator l y-q*l y ≤ K
  unfold SpectrallyNegativeLevy.generator
  rw [hd,hd2,show l y = y from max_eq_right hy0.le]
  change X.σ^2/2*0+X.c*1+(∫ z, J z ∂μ)-q*y ≤ K
  dsimp [K]
  linarith [le_max_left X.c 0,mul_nonneg hq hy0.le]
