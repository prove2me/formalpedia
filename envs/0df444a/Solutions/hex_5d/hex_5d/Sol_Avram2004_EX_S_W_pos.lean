-- Prove2me | solution 1 for Avram2004.EX.S_W_pos
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:05:10.25317+00:00
-- url     : https://prove2.me/submissions/fb5ceac1-d452-4d8a-9685-86944904c2bc

import Definitions.hex_4a.hex_cf.Def_Avram2004_EX_Defs

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX.SHAPE

open Avram2004.Markov92562e40 Avram2004.EX

theorem S_W_mono_pf {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) : Monotone (WW P X q) := by
  show Monotone (Shared.W P X 0 q)
  rw [W_eq_Wq 𝓕 P X hX hq]
  intro x y hxy
  by_cases hx : x ≤ 0
  · have h0 : Wq P X q x = 0 := by unfold Wq; rw [if_pos hx]
    rw [h0]; exact Wq_nonneg 𝓕 P X hX hq y
  · have hy : ¬ y ≤ 0 := fun h => hx (hxy.trans h)
    have hκ := kap_pos 𝓕 P X hX hq
    unfold Wq
    rw [if_neg hx, if_neg hy]
    have h1 : (Gq P X q x).toReal ≤ (Gq P X q y).toReal :=
      ENNReal.toReal_mono (Gq_ne_top 𝓕 P X hX hq y) (Gq_mono P X q hxy)
    have h2 : Real.exp (kap P X q * x) ≤ Real.exp (kap P X q * y) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hκ.le)
    have h3 : 0 ≤ (Gq P X q x).toReal := ENNReal.toReal_nonneg
    apply mul_le_mul (mul_le_mul_of_nonneg_left h2 hκ.le) h1 h3 (by positivity)

theorem Gq_pos {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) {x : ℝ} (hx : 0 < x) : Gq P X q x ≠ 0 := by
  have hXL := hX.isSNLevy
  have := nuq_finite hq
  have hY := measurable_Ynr hXL
  intro hz
  have hS : MeasurableSet {z : ℝ × Ω | -Ynr X z ≤ x} := measurableSet_le hY.neg measurable_const
  have hm : Measurable (fun z => if -Ynr X z ≤ x then
      ENNReal.ofReal (Real.exp (kap P X q * Ynr X z)) else (0 : ℝ≥0∞)) :=
    Measurable.ite hS
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hY)))
      measurable_const
  unfold Gq at hz
  have hae := (lintegral_eq_zero_iff hm).mp hz
  have hS0 : ((nuq q).prod P) {z : ℝ × Ω | -Ynr X z ≤ x} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae] with z hz'
    intro hzS
    have : -Ynr X z ≤ x := hzS
    simp only [Pi.zero_apply] at hz'
    rw [if_pos this] at hz'
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hz'
  rw [Measure.prod_apply_symm hS] at hS0
  have hae2 := (lintegral_eq_zero_iff (measurable_measure_prodMk_right hS)).mp hS0
  obtain ⟨ω, hω⟩ := hae2.exists
  simp only [Pi.zero_apply] at hω

  have hrc : Tendsto (fun r => X r ω) (𝓝[Ici 0] 0) (𝓝 0) := by
    have := hXL.right_continuous ω 0
    rwa [ContinuousWithinAt, hXL.start_zero ω] at this
  have hev : ∀ᶠ r in 𝓝[Ici (0 : ℝ≥0)] (0 : ℝ≥0), X r ω ∈ Ioo (-(x / 2)) (x / 2) :=
    hrc (Ioo_mem_nhds (by linarith) (by linarith))
  have hI : Ici (0 : ℝ≥0) = univ := by ext; simp
  rw [hI, nhdsWithin_univ] at hev
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hsub : Ioo (0 : ℝ) ε ⊆ (fun s => (s, ω)) ⁻¹' {z : ℝ × Ω | -Ynr X z ≤ x} := by
    intro s hs
    simp only [mem_preimage, Set.mem_ofPred_eq]
    have hball' : ∀ u : ℝ≥0, u ≤ Real.toNNReal s → X u ω ∈ Ioo (-(x / 2)) (x / 2) := by
      intro u hu
      apply hball
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg u)]
      have : (u : ℝ) ≤ s := by
        have := NNReal.coe_le_coe.mpr hu
        rwa [Real.coe_toNNReal _ hs.1.le] at this
      linarith [hs.2]
    have hsup : sSup ((fun u => X u ω) '' Iic (Real.toNNReal s)) ≤ x / 2 := by
      apply csSup_le (Set.image_nonempty.mpr nonempty_Iic)
      rintro _ ⟨u, hu, rfl⟩
      exact (hball' u hu).2.le
    have hl := (hball' (Real.toNNReal s) le_rfl).1
    unfold Ynr
    simp only
    linarith
  have hpos : (nuq q) (Ioo 0 ε) ≠ 0 := by
    rw [nuq, Ne, withDensity_apply_eq_zero' (by fun_prop)]
    have : {s : ℝ | ENNReal.ofReal (Real.exp (-(q * s))) ≠ 0} = univ := by
      ext s; simp [Real.exp_pos]
    rw [this, univ_inter, Measure.restrict_apply measurableSet_Ioo,
      Ioo_inter_Ioi, max_self, Real.volume_Ioo]
    simp [hε]
  exact hpos (measure_mono_null hsub hω)

theorem S_W_pos_pf {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) {x : ℝ} (hx : 0 < x) : 0 < WW P X q x := by
  show 0 < Shared.W P X 0 q x
  rw [W_eq_Wq 𝓕 P X hX hq]
  have hκ := kap_pos 𝓕 P X hX hq
  unfold Wq
  rw [if_neg (not_le.mpr hx)]
  have : 0 < (Gq P X q x).toReal :=
    ENNReal.toReal_pos (Gq_pos 𝓕 P X hX hq hx) (Gq_ne_top 𝓕 P X hX hq x)
  positivity


end Avram2004.EX.SHAPE

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open Avram2004 Avram2004.EX Avram2004.Markov92562e40

theorem solution {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) {x : ℝ} (hx : 0 < x) : 0 < WW P X q x :=
  @Avram2004.EX.SHAPE.S_W_pos_pf Ω m 𝓕 P _ X hX q hq x hx
