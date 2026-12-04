-- Prove2me | solution 1 for WasteNotWant.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T21:46:07.365891+00:00
-- url     : https://prove2.me/submissions/72f6dfb7-bea5-498d-bfbc-67f67bc8c4e0

import Mathlib
import Definitions.hex_b4.hex_6f.Def_WasteNotWant_Model
import Theorems.hex_8d.hex_86.Thm_WasteNotWant_benchmark_optimal

open MeasureTheory ProbabilityTheory WasteNotWant

namespace WasteNotWantLemma1Aux

lemma integrable_of_continuous {μ : Measure ℝ} {a b : ℝ} (hμ : IsMarketLaw μ a b)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_iff.mpr hμ.compl_Icc_null] with y hy
  exact hC y (by simpa using hy)

lemma cdf_eq_measureReal_Iic {μ : Measure ℝ} {a b : ℝ} (hμ : IsMarketLaw μ a b) (x : ℝ) :
    cdf μ x = μ.real (Set.Iic x) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  rw [ProbabilityTheory.cdf_eq_real, Measure.real]

lemma one_sub_cdf_eq_measureReal_Ioi {μ : Measure ℝ} {a b : ℝ} (hμ : IsMarketLaw μ a b) (x : ℝ) :
    1 - cdf μ x = μ.real (Set.Ioi x) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  rw [cdf_eq_measureReal_Iic hμ, ← Set.compl_Iic, measureReal_compl measurableSet_Iic]
  simp [Measure.real, measure_univ]

lemma cdf_a {μ : Measure ℝ} {a b : ℝ} (hμ : IsMarketLaw μ a b) : cdf μ a = 0 := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : NullSingletonClass μ := hμ.nullSingleton
  rw [cdf_eq_measureReal_Iic hμ, Measure.real]
  have hIio : μ (Set.Iio a) = 0 :=
    measure_mono_null (fun y (hy : y < a) => fun hmem => not_lt.mpr hmem.1 hy) hμ.compl_Icc_null
  have hIic : μ (Set.Iic a) = 0 := by
    rw [← Set.Iio_union_right, measure_union_null hIio (measure_singleton a)]
  simp [hIic]

lemma cdf_b {μ : Measure ℝ} {a b : ℝ} (hμ : IsMarketLaw μ a b) : cdf μ b = 1 := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hIoi : μ (Set.Ioi b) = 0 :=
    measure_mono_null (fun y (hy : b < y) => fun hmem => not_lt.mpr hmem.2 hy) hμ.compl_Icc_null
  have h1 := one_sub_cdf_eq_measureReal_Ioi hμ b
  rw [Measure.real, hIoi] at h1
  simp at h1
  linarith

lemma cdf_continuous {μ : Measure ℝ} {a b : ℝ} (hμ : IsMarketLaw μ a b) :
    Continuous (cdf μ) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : NullSingletonClass μ := hμ.nullSingleton
  rw [continuous_iff_continuousAt]
  intro x
  have hmeas : (cdf μ).measure {x} = 0 := by
    rw [ProbabilityTheory.measure_cdf]
    exact measure_singleton x
  rw [StieltjesFunction.measure_singleton] at hmeas
  have hle : Function.leftLim (cdf μ) x ≤ cdf μ x :=
    (cdf μ).mono.leftLim_le le_rfl
  have hsub : cdf μ x - Function.leftLim (cdf μ) x ≤ 0 :=
    ENNReal.ofReal_eq_zero.mp hmeas
  have hleft : Function.leftLim (cdf μ) x = cdf μ x := by linarith
  have hlt : Filter.Tendsto (cdf μ) (nhdsWithin x (Set.Iio x)) (nhds (cdf μ x)) := by
    rw [← hleft]
    exact (cdf μ).mono.tendsto_leftLim x
  have hge : Filter.Tendsto (cdf μ) (nhdsWithin x (Set.Ici x)) (nhds (cdf μ x)) :=
    (cdf μ).right_continuous x
  have hsup := hlt.sup hge
  rw [← nhdsWithin_union, Set.Iio_union_Ici, nhdsWithin_univ] at hsup
  exact hsup

lemma cdf_strictMonoOn {μ : Measure ℝ} {a b : ℝ} (hμ : IsMarketLaw μ a b) :
    StrictMonoOn (cdf μ) (Set.Icc a b) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  intro s hs t ht hst
  rw [cdf_eq_measureReal_Iic hμ, cdf_eq_measureReal_Iic hμ]
  have hdisj : Disjoint (Set.Iic s) (Set.Ioc s t) :=
    Set.disjoint_left.mpr (fun _ h1 h2 => not_lt.mpr h1 h2.1)
  have hunion : Set.Iic s ∪ Set.Ioc s t = Set.Iic t := Set.Iic_union_Ioc_eq_Iic hst.le
  have hadd : μ.real (Set.Iic t) = μ.real (Set.Iic s) + μ.real (Set.Ioc s t) := by
    rw [← hunion, measureReal_union hdisj measurableSet_Ioc]
  have hpos : 0 < μ.real (Set.Ioc s t) := by
    have h1 : 0 < μ (Set.Ioo s t) := hμ.Ioo_pos s t hs.1 hst ht.2
    have h2 : 0 < μ (Set.Ioc s t) := lt_of_lt_of_le h1 (measure_mono Set.Ioo_subset_Ioc_self)
    exact ENNReal.toReal_pos h2.ne' (measure_ne_top μ _)
  linarith

lemma mem_Ioo_of_cdf_mem_Ioo {μ : Measure ℝ} {a b : ℝ} (hμ : IsMarketLaw μ a b)
    (x : ℝ) (h0 : 0 < cdf μ x) (h1 : cdf μ x < 1) : a < x ∧ x < b := by
  constructor
  · by_contra hle
    push Not at hle
    have : cdf μ x ≤ cdf μ a := (cdf μ).mono hle
    rw [cdf_a hμ] at this
    linarith
  · by_contra hle
    push Not at hle
    have : cdf μ b ≤ cdf μ x := (cdf μ).mono hle
    rw [cdf_b hμ] at this
    linarith

lemma exists_unique_cdf_eq {μ : Measure ℝ} {a b : ℝ} (hμ : IsMarketLaw μ a b)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃! z : ℝ, cdf μ z = p := by
  have hmem : p ∈ Set.Icc (cdf μ a) (cdf μ b) := by
    rw [cdf_a hμ, cdf_b hμ]
    exact ⟨hp0.le, hp1.le⟩
  obtain ⟨z, _, hz⟩ :=
    intermediate_value_Icc hμ.a_lt_b.le (cdf_continuous hμ).continuousOn hmem
  refine ⟨z, hz, ?_⟩
  intro w hw
  have hz' := mem_Ioo_of_cdf_mem_Ioo hμ z (by linarith) (by linarith)
  have hw' := mem_Ioo_of_cdf_mem_Ioo hμ w (by linarith) (by linarith)
  rcases lt_trichotomy w z with hlt | rfl | hgt
  · have hlt' := cdf_strictMonoOn hμ ⟨hw'.1.le, hw'.2.le⟩ ⟨hz'.1.le, hz'.2.le⟩ hlt
    linarith
  · rfl
  · have hgt' := cdf_strictMonoOn hμ ⟨hz'.1.le, hz'.2.le⟩ ⟨hw'.1.le, hw'.2.le⟩ hgt
    linarith

lemma integral_min_sub_lt_of_ne {μ : Measure ℝ} {a b k u u0 : ℝ}
    (hμ : IsMarketLaw μ a b) (hk : 0 < k)
    (ha : a < u0 / k) (hb : u0 / k < b) (hne : u ≠ u0) :
    (∫ y, min (k * y) u ∂μ) - (∫ y, min (k * y) u0 ∂μ) < (u - u0) * (1 - cdf μ (u0 / k)) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hint_u : Integrable (fun y => min (k * y) u) μ :=
    integrable_of_continuous hμ ((continuous_const.mul continuous_id).min continuous_const)
  have hint_u0 : Integrable (fun y => min (k * y) u0) μ :=
    integrable_of_continuous hμ ((continuous_const.mul continuous_id).min continuous_const)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · set s := max a (u / k)
    have hsu0 : s < u0 / k := max_lt ha (div_lt_div_of_pos_right hlt hk)
    let m := (s + u0 / k) / 2
    have hsm : s < m := by show s < (s + u0 / k) / 2; linarith
    have hmu0 : m < u0 / k := by show (s + u0 / k) / 2 < u0 / k; linarith
    have ham : a ≤ m := le_trans (le_max_left _ _) hsm.le
    set E := Set.Ioo m (u0 / k)
    let ε := k * m - u
    have hε : 0 < ε := by
      have h1 : u / k < m := lt_of_le_of_lt (le_max_right _ _) hsm
      have h2 : u < k * m := (div_lt_iff₀' hk).mp h1
      show 0 < k * m - u; linarith
    let L : ℝ → ℝ := (Set.Ioi (u0 / k)).indicator (fun _ => u0 - u)
    let B : ℝ → ℝ := E.indicator (fun _ => ε)
    have hEmeas : MeasurableSet E := measurableSet_Ioo
    have hintL : Integrable L μ :=
      (integrable_const (u0 - u)).indicator measurableSet_Ioi
    have hintB : Integrable B μ :=
      (integrable_const ε).indicator hEmeas
    have hpt : ∀ y, L y + B y ≤ min (k * y) u0 - min (k * y) u := by
      intro y
      by_cases hy1 : y ∈ Set.Ioi (u0 / k)
      · have hy1' : u0 / k < y := hy1
        have hy2 : y ∉ E := fun h => not_lt.mpr h.2.le hy1'
        have hky : u0 < k * y := (div_lt_iff₀' hk).mp hy1'
        simp only [L, B, Set.indicator_of_mem hy1, Set.indicator_of_notMem hy2, add_zero]
        rw [min_eq_right hky.le, min_eq_right (le_trans hlt.le hky.le)]
      · simp only [L, Set.indicator_of_notMem hy1, zero_add]
        by_cases hy2 : y ∈ E
        · simp only [B, Set.indicator_of_mem hy2]
          have hkm : k * m < k * y := mul_lt_mul_of_pos_left hy2.1 hk
          have h1 : u < k * y := by show u < k * y; linarith [show ε = k * m - u from rfl]
          have h2 : k * y < u0 := (lt_div_iff₀' hk).mp hy2.2
          rw [min_eq_left h2.le, min_eq_right h1.le]
          show k * m - u ≤ k * y - u
          linarith
        · simp only [B, Set.indicator_of_notMem hy2]
          exact sub_nonneg.mpr (min_le_min_left (k * y) hlt.le)
    have hmono : ∫ y, (L y + B y) ∂μ ≤ ∫ y, (min (k * y) u0 - min (k * y) u) ∂μ :=
      integral_mono (hintL.add hintB) (hint_u0.sub hint_u) hpt
    rw [integral_add hintL hintB, integral_sub hint_u0 hint_u] at hmono
    have hIL : ∫ y, L y ∂μ = (u0 - u) * (1 - cdf μ (u0 / k)) := by
      simp only [L, integral_indicator_const _ measurableSet_Ioi, smul_eq_mul,
        one_sub_cdf_eq_measureReal_Ioi hμ, mul_comm]
    have hIB : ∫ y, B y ∂μ = μ.real E * ε := by
      simp only [B, integral_indicator_const _ hEmeas, smul_eq_mul]
    have hEpos : 0 < μ.real E :=
      ENNReal.toReal_pos (hμ.Ioo_pos m (u0 / k) ham hmu0 hb.le).ne' (measure_ne_top μ _)
    have hpos : 0 < μ.real E * ε := mul_pos hEpos hε
    linarith
  · set t := min b (u / k)
    have hu0t : u0 / k < t := lt_min hb (div_lt_div_of_pos_right hgt hk)
    let m := (u0 / k + t) / 2
    have hu0m : u0 / k < m := by show u0 / k < (u0 / k + t) / 2; linarith
    have hmt : m < t := by show (u0 / k + t) / 2 < t; linarith
    have hmb : m ≤ b := le_trans hmt.le (min_le_left _ _)
    set E := Set.Ioo (u0 / k) m
    let ε := u - k * m
    have hε : 0 < ε := by
      have h1 : m < u / k := lt_of_lt_of_le hmt (min_le_right _ _)
      have h2 : k * m < u := (lt_div_iff₀' hk).mp h1
      show 0 < u - k * m; linarith
    let U : ℝ → ℝ := (Set.Ioi (u0 / k)).indicator (fun _ => u - u0)
    let B : ℝ → ℝ := E.indicator (fun _ => ε)
    have hEmeas : MeasurableSet E := measurableSet_Ioo
    have hintU : Integrable U μ :=
      (integrable_const (u - u0)).indicator measurableSet_Ioi
    have hintB : Integrable B μ :=
      (integrable_const ε).indicator hEmeas
    have hpt : ∀ y, (min (k * y) u - min (k * y) u0) + B y ≤ U y := by
      intro y
      by_cases hy1 : y ∈ Set.Ioi (u0 / k)
      · have hy1' : u0 / k < y := hy1
        simp only [U, Set.indicator_of_mem hy1]
        have hky0 : u0 < k * y := (div_lt_iff₀' hk).mp hy1'
        rw [min_eq_right hky0.le]
        by_cases hy2 : y ∈ E
        · simp only [B, Set.indicator_of_mem hy2]
          have h1 : k * y < k * m := mul_lt_mul_of_pos_left hy2.2 hk
          have h2 : min (k * y) u ≤ k * y := min_le_left _ _
          show min (k * y) u - u0 + (u - k * m) ≤ u - u0
          linarith
        · simp only [B, Set.indicator_of_notMem hy2, add_zero]
          have : min (k * y) u ≤ u := min_le_right _ _
          linarith
      · have hy1' : ¬ u0 / k < y := hy1
        have hy2 : y ∉ E := fun h => hy1' h.1
        have hky0 : k * y ≤ u0 := by
          push Not at hy1'
          exact (le_div_iff₀' hk).mp hy1'
        simp only [U, B, Set.indicator_of_notMem hy1, Set.indicator_of_notMem hy2, add_zero]
        rw [min_eq_left (le_trans hky0 hgt.le), min_eq_left hky0, sub_self]
    have hint_sub : Integrable (fun y => min (k * y) u - min (k * y) u0) μ := hint_u.sub hint_u0
    have hmono : ∫ y, ((min (k * y) u - min (k * y) u0) + B y) ∂μ ≤ ∫ y, U y ∂μ :=
      integral_mono (hint_sub.add hintB) hintU hpt
    rw [integral_add hint_sub hintB, integral_sub hint_u hint_u0] at hmono
    have hIU : ∫ y, U y ∂μ = (u - u0) * (1 - cdf μ (u0 / k)) := by
      simp only [U, integral_indicator_const _ measurableSet_Ioi, smul_eq_mul,
        one_sub_cdf_eq_measureReal_Ioi hμ, mul_comm]
    have hIB : ∫ y, B y ∂μ = μ.real E * ε := by
      simp only [B, integral_indicator_const _ hEmeas, smul_eq_mul]
    have hEpos : 0 < μ.real E :=
      ENNReal.toReal_pos (hμ.Ioo_pos (u0 / k) m ha.le hu0m hmb).ne' (measure_ne_top μ _)
    have hpos : 0 < μ.real E * ε := mul_pos hEpos hε
    linarith

lemma stage2Rule_identities (P : Params) {δ x q : ℝ}
    (hpos : 0 < P.pf - (P.c + δ)) (hqx : q ≤ x) (y : ℝ) :
    stage2Rule P δ x q y = min (demand P y) x - min (demand P y) q ∧
    min (demand P y) (q + stage2Rule P δ x q y) = min (demand P y) x := by
  unfold stage2Rule
  rw [if_pos hpos]
  rcases le_total (demand P y) q with h1 | h1
  · have h2 : demand P y ≤ x := le_trans h1 hqx
    rw [max_eq_right (by linarith), min_eq_left (by linarith), min_eq_left h2, min_eq_left h1]
    constructor <;> [linarith; simp [min_eq_left h1]]
  · rcases le_total (demand P y) x with h2 | h2
    · rw [max_eq_left (by linarith), min_eq_left (by linarith), min_eq_left h2, min_eq_right h1]
      constructor
      · rfl
      · have : q + (demand P y - q) = demand P y := by ring
        rw [this, min_self]
    · rw [max_eq_left (by linarith), min_eq_right (by linarith), min_eq_right h2, min_eq_right h1]
      constructor
      · rfl
      · have : q + (x - q) = x := by ring
        rw [this, min_eq_right h2]

lemma qrProfit_sep (P : Params) {μ : Measure ℝ} {a b δ x q : ℝ}
    (hμ : IsMarketLaw μ a b) (hpos : 0 < P.pf - (P.c + δ)) (hqx : q ≤ x) :
    qrProfit P μ δ x q =
      ((P.pf - P.c - δ) * (∫ y, min (demand P y) x ∂μ) - P.cm * x) +
      ((P.c + δ) * (∫ y, min (demand P y) q ∂μ) - P.c * q) := by
  have h1 : (fun y => min (demand P y) (q + stage2Rule P δ x q y)) =
      (fun y => min (demand P y) x) :=
    funext fun y => (stage2Rule_identities P hpos hqx y).2
  have h2 : (fun y => stage2Rule P δ x q y) =
      (fun y => min (demand P y) x - min (demand P y) q) :=
    funext fun y => (stage2Rule_identities P hpos hqx y).1
  have hint_x : Integrable (fun y => min (demand P y) x) μ :=
    integrable_of_continuous hμ ((continuous_const.mul continuous_id).min continuous_const)
  have hint_q : Integrable (fun y => min (demand P y) q) μ :=
    integrable_of_continuous hμ ((continuous_const.mul continuous_id).min continuous_const)
  unfold qrProfit
  rw [h1, h2, integral_sub hint_x hint_q]
  ring

lemma stage2Rule_diag (P : Params) (δ x y : ℝ) : stage2Rule P δ x x y = 0 := by
  unfold stage2Rule
  split_ifs with h
  · rw [sub_self]
    exact min_eq_right (le_max_right _ _)
  · rfl

lemma threshold_lt (P : Params) : threshold P < P.pf - P.c - P.cm := by
  have hcm_c : 0 < P.cm + P.c := by linarith [P.c_nonneg, P.cm_pos]
  have hmargin : 0 < P.pf - P.c - P.cm := by linarith [P.c_add_cm_lt_pf]
  unfold threshold
  have h1 : (P.pf / (P.cm + P.c) - 1) * P.c * (P.cm + P.c) =
      (P.pf - P.c - P.cm) * P.c := by
    field_simp [hcm_c.ne']
    ring
  have h2 : (P.pf - P.c - P.cm) * P.c < (P.pf - P.c - P.cm) * (P.cm + P.c) := by
    nlinarith [P.cm_pos]
  nlinarith

end WasteNotWantLemma1Aux

open WasteNotWantLemma1Aux

theorem solution (P : Params) {μ : Measure ℝ} {a b : ℝ} (hμ : IsMarketLaw μ a b)
    {δ : ℝ} (hδ : 0 < δ) :
    (δ < threshold P →
      (∀ x q : ℝ, IsQROptimal P μ δ x q ↔
        cdf μ (x / (1 - P.pf)) = 1 - P.cm / (P.pf - P.c - δ) ∧
        cdf μ (q / (1 - P.pf)) = 1 - P.c / (P.c + δ)) ∧
      (∃ x q : ℝ, IsQROptimal P μ δ x q) ∧
      ∀ x q : ℝ, IsQROptimal P μ δ x q → q < x ∧ 0 < ∫ y, stage2Rule P δ x q y ∂μ) ∧
    (threshold P ≤ δ →
      (∀ x q : ℝ, IsQROptimal P μ δ x q ↔
        cdf μ (x / (1 - P.pf)) = 1 - (P.cm + P.c) / P.pf ∧ q = x) ∧
      (∃ x q : ℝ, IsQROptimal P μ δ x q) ∧
      ∀ x q : ℝ, IsQROptimal P μ δ x q → ∀ y : ℝ, stage2Rule P δ x q y = 0) := by
  have hk : 0 < 1 - P.pf := by linarith [P.pf_lt_one]
  have hpf : 0 < P.pf := by linarith [P.c_nonneg, P.cm_pos, P.c_add_cm_lt_pf]
  have hcm_c : 0 < P.cm + P.c := by linarith [P.c_nonneg, P.cm_pos]
  constructor
  · -- Part (i): δ < threshold P
    intro hδ_lt
    have hc_pos : 0 < P.c := by
      by_contra hle
      push Not at hle
      have hc0 : P.c = 0 := le_antisymm hle P.c_nonneg
      have hth0 : threshold P = 0 := by simp [threshold, hc0]
      linarith
    have hδ_lt_margin : δ < P.pf - P.c - P.cm := lt_trans hδ_lt (threshold_lt P)
    have hdenom1 : 0 < P.pf - P.c - δ := by linarith [P.cm_pos]
    have hpos_s2 : 0 < P.pf - (P.c + δ) := by linarith
    have hdenom2 : 0 < P.c + δ := by linarith
    set p1 := 1 - P.cm / (P.pf - P.c - δ)
    set p2 := 1 - P.c / (P.c + δ)
    have hp1_0 : 0 < p1 := by
      have : P.cm / (P.pf - P.c - δ) < 1 := (div_lt_one hdenom1).mpr (by linarith)
      linarith
    have hp1_1 : p1 < 1 := by
      have : 0 < P.cm / (P.pf - P.c - δ) := div_pos P.cm_pos hdenom1
      linarith
    have hp2_0 : 0 < p2 := by
      have : P.c / (P.c + δ) < 1 := (div_lt_one hdenom2).mpr (by linarith)
      linarith
    have hp2_1 : p2 < 1 := by
      have : 0 < P.c / (P.c + δ) := div_pos hc_pos hdenom2
      linarith
    have hp2_lt_p1 : p2 < p1 := by
      have hnum : 0 < P.c * (P.pf - P.c - δ) - P.cm * (P.c + δ) := by
        have hth : threshold P * (P.cm + P.c) = (P.pf - P.c - P.cm) * P.c := by
          unfold threshold
          field_simp [hcm_c.ne']
          ring
        have : δ * (P.cm + P.c) < threshold P * (P.cm + P.c) :=
          mul_lt_mul_of_pos_right hδ_lt hcm_c
        linarith
      have hdiv : P.cm / (P.pf - P.c - δ) < P.c / (P.c + δ) := by
        rw [div_lt_div_iff₀ hdenom1 hdenom2]
        linarith
      linarith
    obtain ⟨z1, hz1, hz1_uniq⟩ := exists_unique_cdf_eq hμ hp1_0 hp1_1
    obtain ⟨z2, hz2, hz2_uniq⟩ := exists_unique_cdf_eq hμ hp2_0 hp2_1
    have hz1_mem : a < z1 ∧ z1 < b := mem_Ioo_of_cdf_mem_Ioo hμ z1 (by linarith) (by linarith)
    have hz2_mem : a < z2 ∧ z2 < b := mem_Ioo_of_cdf_mem_Ioo hμ z2 (by linarith) (by linarith)
    have hz2_lt_z1 : z2 < z1 := by
      by_contra hle
      push Not at hle
      have := (cdf μ).mono hle
      linarith
    set xQ := (1 - P.pf) * z1
    set qQ := (1 - P.pf) * z2
    have hxQ_div : xQ / (1 - P.pf) = z1 := mul_div_cancel_left₀ z1 hk.ne'
    have hqQ_div : qQ / (1 - P.pf) = z2 := mul_div_cancel_left₀ z2 hk.ne'
    have hqQ_lt_xQ : qQ < xQ := mul_lt_mul_of_pos_left hz2_lt_z1 hk
    have hqQ_nonneg : 0 ≤ qQ := mul_nonneg hk.le (le_trans hμ.a_nonneg hz2_mem.1.le)
    have hfeasQ : (xQ, qQ) ∈ feasibleDecisions := ⟨hqQ_nonneg, hqQ_lt_xQ.le⟩
    have hh1 : ∀ x : ℝ, x ≠ xQ →
        ((P.pf - P.c - δ) * (∫ y, min (demand P y) x ∂μ) - P.cm * x) <
        ((P.pf - P.c - δ) * (∫ y, min (demand P y) xQ ∂μ) - P.cm * xQ) := by
      intro x hne
      have hlt := integral_min_sub_lt_of_ne hμ hk (hxQ_div ▸ hz1_mem.1) (hxQ_div ▸ hz1_mem.2) hne
      rw [hxQ_div, hz1] at hlt
      have h1sub : 1 - p1 = P.cm / (P.pf - P.c - δ) := by ring
      rw [h1sub] at hlt
      have hmul := mul_lt_mul_of_pos_left hlt hdenom1
      have hrhs : (P.pf - P.c - δ) * ((x - xQ) * (P.cm / (P.pf - P.c - δ))) = (x - xQ) * P.cm := by
        field_simp [hdenom1.ne']
      unfold demand
      linarith
    have hh2 : ∀ q : ℝ, q ≠ qQ →
        ((P.c + δ) * (∫ y, min (demand P y) q ∂μ) - P.c * q) <
        ((P.c + δ) * (∫ y, min (demand P y) qQ ∂μ) - P.c * qQ) := by
      intro q hne
      have hlt := integral_min_sub_lt_of_ne hμ hk (hqQ_div ▸ hz2_mem.1) (hqQ_div ▸ hz2_mem.2) hne
      rw [hqQ_div, hz2] at hlt
      have h1sub : 1 - p2 = P.c / (P.c + δ) := by ring
      rw [h1sub] at hlt
      have hmul := mul_lt_mul_of_pos_left hlt hdenom2
      have hrhs : (P.c + δ) * ((q - qQ) * (P.c / (P.c + δ))) = (q - qQ) * P.c := by
        field_simp [hdenom2.ne']
      unfold demand
      linarith
    have hstrict : ∀ d ∈ feasibleDecisions, d ≠ (xQ, qQ) →
        qrProfit P μ δ d.1 d.2 < qrProfit P μ δ xQ qQ := by
      intro ⟨x, q⟩ ⟨_, hqx⟩ hne
      rw [qrProfit_sep P hμ hpos_s2 hqx, qrProfit_sep P hμ hpos_s2 hqQ_lt_xQ.le]
      by_cases hx : x = xQ
      · subst hx
        have hq : q ≠ qQ := fun h => hne (Prod.ext rfl h)
        linarith [hh2 q hq]
      · by_cases hq : q = qQ
        · subst hq
          linarith [hh1 x hx]
        · linarith [hh1 x hx, hh2 q hq]
    have hoptQ : IsQROptimal P μ δ xQ qQ := by
      refine ⟨hfeasQ, ?_⟩
      intro d hd
      by_cases heq : d = (xQ, qQ)
      · rw [heq]; exact le_refl (qrProfit P μ δ xQ qQ)
      · exact (hstrict d hd heq).le
    have hiff : ∀ x q : ℝ, IsQROptimal P μ δ x q ↔
        cdf μ (x / (1 - P.pf)) = p1 ∧ cdf μ (q / (1 - P.pf)) = p2 := by
      intro x q
      constructor
      · intro hopt
        by_contra hnot
        have hne : (x, q) ≠ (xQ, qQ) := by
          intro heq
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact hnot ⟨by rw [hxQ_div, hz1], by rw [hqQ_div, hz2]⟩
        have hlt := hstrict (x, q) hopt.1 hne
        have hge : qrProfit P μ δ xQ qQ ≤ qrProfit P μ δ x q := hopt.2 hfeasQ
        linarith
      · rintro ⟨hx, hq⟩
        have hx_eq : x = xQ := by
          have := congrArg (fun t => (1 - P.pf) * t) (hz1_uniq (x / (1 - P.pf)) hx)
          simpa [xQ, mul_div_cancel₀ _ hk.ne'] using this
        have hq_eq : q = qQ := by
          have := congrArg (fun t => (1 - P.pf) * t) (hz2_uniq (q / (1 - P.pf)) hq)
          simpa [qQ, mul_div_cancel₀ _ hk.ne'] using this
        rw [hx_eq, hq_eq]
        exact hoptQ
    refine ⟨hiff, ⟨xQ, qQ, hoptQ⟩, ?_⟩
    intro x q hopt
    have hpair := (hiff x q).mp hopt
    have hx_eq : x = xQ := by
      have := congrArg (fun t => (1 - P.pf) * t) (hz1_uniq (x / (1 - P.pf)) hpair.1)
      simpa [xQ, mul_div_cancel₀ _ hk.ne'] using this
    have hq_eq : q = qQ := by
      have := congrArg (fun t => (1 - P.pf) * t) (hz2_uniq (q / (1 - P.pf)) hpair.2)
      simpa [qQ, mul_div_cancel₀ _ hk.ne'] using this
    subst hx_eq; subst hq_eq
    refine ⟨hqQ_lt_xQ, ?_⟩
    have hfn : (fun y => stage2Rule P δ xQ qQ y) =
        (fun y => min (demand P y) xQ - min (demand P y) qQ) :=
      funext fun y => (stage2Rule_identities P hpos_s2 hqQ_lt_xQ.le y).1
    have hint_x : Integrable (fun y => min (demand P y) xQ) μ :=
      integrable_of_continuous hμ ((continuous_const.mul continuous_id).min continuous_const)
    have hint_q : Integrable (fun y => min (demand P y) qQ) μ :=
      integrable_of_continuous hμ ((continuous_const.mul continuous_id).min continuous_const)
    rw [hfn, integral_sub hint_x hint_q]
    have hlt := integral_min_sub_lt_of_ne hμ hk (hxQ_div ▸ hz1_mem.1) (hxQ_div ▸ hz1_mem.2) hqQ_lt_xQ.ne
    rw [hxQ_div, hz1] at hlt
    have hneg : (qQ - xQ) * (1 - p1) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    unfold demand
    linarith
  · -- Part (ii): threshold P ≤ δ
    intro hδ_ge
    by_cases hpos_s2 : 0 < P.pf - (P.c + δ)
    · -- Subcase (ii.b): 0 < P.pf - (P.c + δ) and threshold P ≤ δ
      set pB := 1 - (P.cm + P.c) / P.pf
      have hpB0 : 0 < pB := by
        have : (P.cm + P.c) / P.pf < 1 := (div_lt_one hpf).mpr (by linarith [P.c_add_cm_lt_pf])
        linarith
      have hpB1 : pB < 1 := by
        have : 0 < (P.cm + P.c) / P.pf := div_pos hcm_c hpf
        linarith
      obtain ⟨zB, hzB, hzB_uniq⟩ := exists_unique_cdf_eq hμ hpB0 hpB1
      have hzB_mem : a < zB ∧ zB < b := mem_Ioo_of_cdf_mem_Ioo hμ zB (by linarith) (by linarith)
      set xB := (1 - P.pf) * zB
      have hxB_div : xB / (1 - P.pf) = zB := mul_div_cancel_left₀ zB hk.ne'
      have hxB_nonneg : 0 ≤ xB := mul_nonneg hk.le (le_trans hμ.a_nonneg hzB_mem.1.le)
      have hfeasB : (xB, xB) ∈ feasibleDecisions := ⟨hxB_nonneg, le_refl xB⟩
      have hdenom1 : 0 < P.pf - P.c - δ := by linarith
      have hdenom2 : 0 < P.c + δ := by linarith [P.c_nonneg]
      set s1 := (P.pf - P.c - δ) * ((P.cm + P.c) / P.pf) - P.cm
      set s2 := (P.c + δ) * ((P.cm + P.c) / P.pf) - P.c
      have hs_sum : s1 + s2 = 0 := by
        show ((P.pf - P.c - δ) * ((P.cm + P.c) / P.pf) - P.cm) +
             ((P.c + δ) * ((P.cm + P.c) / P.pf) - P.c) = 0
        field_simp [hpf.ne']
        ring
      have hs2_nonneg : 0 ≤ s2 := by
        have hth : threshold P * (P.cm + P.c) = (P.pf - P.c - P.cm) * P.c := by
          unfold threshold
          field_simp [hcm_c.ne']
          ring
        have hmul : threshold P * (P.cm + P.c) ≤ δ * (P.cm + P.c) :=
          mul_le_mul_of_nonneg_right hδ_ge hcm_c.le
        have hs2_mul : s2 * P.pf = (P.c + δ) * (P.cm + P.c) - P.c * P.pf := by
          show ((P.c + δ) * ((P.cm + P.c) / P.pf) - P.c) * P.pf = _
          field_simp [hpf.ne']
        nlinarith
      have hh1_le : ∀ x : ℝ,
          ((P.pf - P.c - δ) * (∫ y, min (demand P y) x ∂μ) - P.cm * x) -
          ((P.pf - P.c - δ) * (∫ y, min (demand P y) xB ∂μ) - P.cm * xB) ≤ s1 * (x - xB) := by
        intro x
        by_cases hne : x = xB
        · subst hne; simp
        · have hlt := integral_min_sub_lt_of_ne hμ hk (hxB_div ▸ hzB_mem.1) (hxB_div ▸ hzB_mem.2) hne
          rw [hxB_div, hzB] at hlt
          have h1sub : 1 - pB = (P.cm + P.c) / P.pf := by ring
          rw [h1sub] at hlt
          have hmul := mul_lt_mul_of_pos_left hlt hdenom1
          unfold demand
          have : s1 * (x - xB) = (P.pf - P.c - δ) * ((x - xB) * ((P.cm + P.c) / P.pf)) - P.cm * (x - xB) := by
            show ((P.pf - P.c - δ) * ((P.cm + P.c) / P.pf) - P.cm) * (x - xB) = _
            ring
          linarith
      have hh1_lt : ∀ x : ℝ, x ≠ xB →
          ((P.pf - P.c - δ) * (∫ y, min (demand P y) x ∂μ) - P.cm * x) -
          ((P.pf - P.c - δ) * (∫ y, min (demand P y) xB ∂μ) - P.cm * xB) < s1 * (x - xB) := by
        intro x hne
        have hlt := integral_min_sub_lt_of_ne hμ hk (hxB_div ▸ hzB_mem.1) (hxB_div ▸ hzB_mem.2) hne
        rw [hxB_div, hzB] at hlt
        have h1sub : 1 - pB = (P.cm + P.c) / P.pf := by ring
        rw [h1sub] at hlt
        have hmul := mul_lt_mul_of_pos_left hlt hdenom1
        unfold demand
        have : s1 * (x - xB) = (P.pf - P.c - δ) * ((x - xB) * ((P.cm + P.c) / P.pf)) - P.cm * (x - xB) := by
          show ((P.pf - P.c - δ) * ((P.cm + P.c) / P.pf) - P.cm) * (x - xB) = _
          ring
        linarith
      have hh2_le : ∀ q : ℝ,
          ((P.c + δ) * (∫ y, min (demand P y) q ∂μ) - P.c * q) -
          ((P.c + δ) * (∫ y, min (demand P y) xB ∂μ) - P.c * xB) ≤ s2 * (q - xB) := by
        intro q
        by_cases hne : q = xB
        · subst hne; simp
        · have hlt := integral_min_sub_lt_of_ne hμ hk (hxB_div ▸ hzB_mem.1) (hxB_div ▸ hzB_mem.2) hne
          rw [hxB_div, hzB] at hlt
          have h1sub : 1 - pB = (P.cm + P.c) / P.pf := by ring
          rw [h1sub] at hlt
          have hmul := mul_lt_mul_of_pos_left hlt hdenom2
          unfold demand
          have : s2 * (q - xB) = (P.c + δ) * ((q - xB) * ((P.cm + P.c) / P.pf)) - P.c * (q - xB) := by
            show ((P.c + δ) * ((P.cm + P.c) / P.pf) - P.c) * (q - xB) = _
            ring
          linarith
      have hh2_lt : ∀ q : ℝ, q ≠ xB →
          ((P.c + δ) * (∫ y, min (demand P y) q ∂μ) - P.c * q) -
          ((P.c + δ) * (∫ y, min (demand P y) xB ∂μ) - P.c * xB) < s2 * (q - xB) := by
        intro q hne
        have hlt := integral_min_sub_lt_of_ne hμ hk (hxB_div ▸ hzB_mem.1) (hxB_div ▸ hzB_mem.2) hne
        rw [hxB_div, hzB] at hlt
        have h1sub : 1 - pB = (P.cm + P.c) / P.pf := by ring
        rw [h1sub] at hlt
        have hmul := mul_lt_mul_of_pos_left hlt hdenom2
        unfold demand
        have : s2 * (q - xB) = (P.c + δ) * ((q - xB) * ((P.cm + P.c) / P.pf)) - P.c * (q - xB) := by
          show ((P.c + δ) * ((P.cm + P.c) / P.pf) - P.c) * (q - xB) = _
          ring
        linarith
      have hstrict : ∀ d ∈ feasibleDecisions, d ≠ (xB, xB) →
          qrProfit P μ δ d.1 d.2 < qrProfit P μ δ xB xB := by
        intro ⟨x, q⟩ ⟨_, hqx⟩ hne
        rw [qrProfit_sep P hμ hpos_s2 hqx, qrProfit_sep P hμ hpos_s2 (le_refl xB)]
        have hlin : s1 * (x - xB) + s2 * (q - xB) ≤ 0 := by
          have : s1 * (x - xB) + s2 * (q - xB) = -s2 * (x - q) := by
            have : s1 = -s2 := by linarith
            rw [this]; ring
          rw [this]
          nlinarith
        by_cases hx : x = xB
        · have hq : q ≠ xB := fun h => hne (Prod.ext hx h)
          linarith [hh1_le x, hh2_lt q hq]
        · linarith [hh1_lt x hx, hh2_le q]
      have hoptB : IsQROptimal P μ δ xB xB := by
        refine ⟨hfeasB, ?_⟩
        intro d hd
        by_cases heq : d = (xB, xB)
        · rw [heq]; exact le_refl (qrProfit P μ δ xB xB)
        · exact (hstrict d hd heq).le
      have hiff : ∀ x q : ℝ, IsQROptimal P μ δ x q ↔
          cdf μ (x / (1 - P.pf)) = pB ∧ q = x := by
        intro x q
        constructor
        · intro hopt
          by_contra hnot
          have hne : (x, q) ≠ (xB, xB) := by
            intro heq
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact hnot ⟨by rw [hxB_div, hzB], rfl⟩
          have hlt := hstrict (x, q) hopt.1 hne
          have hge : qrProfit P μ δ xB xB ≤ qrProfit P μ δ x q := hopt.2 hfeasB
          linarith
        · rintro ⟨hx, hqx⟩
          have hx_eq : x = xB := by
            have := congrArg (fun t => (1 - P.pf) * t) (hzB_uniq (x / (1 - P.pf)) hx)
            simpa [xB, mul_div_cancel₀ _ hk.ne'] using this
          rw [hqx, hx_eq]
          exact hoptB
      refine ⟨hiff, ⟨xB, xB, hoptB⟩, ?_⟩
      intro x q hopt y
      have hqx := ((hiff x q).mp hopt).2
      rw [hqx]
      exact stage2Rule_diag P δ x y
    · -- Subcase (ii.a): ¬(0 < P.pf - (P.c + δ)), so stage2Rule = 0 identically
      have hs2_zero : ∀ x q y : ℝ, stage2Rule P δ x q y = 0 := by
        intro x q y
        unfold stage2Rule
        rw [if_neg hpos_s2]
      have hprof_eq : ∀ x q : ℝ, qrProfit P μ δ x q = benchmarkProfit P μ x q := by
        intro x q
        unfold qrProfit benchmarkProfit
        simp [hs2_zero]
      have hopt_iff : ∀ x q : ℝ, IsQROptimal P μ δ x q ↔ IsBenchmarkOptimal P μ x q := by
        intro x q
        unfold IsQROptimal IsBenchmarkOptimal IsMaxOn IsMaxFilter
        simp [hprof_eq]
      obtain ⟨hb_iff, xB, qB, hb_opt⟩ := benchmark_optimal P hμ
      refine ⟨?_, ⟨xB, qB, (hopt_iff xB qB).mpr hb_opt⟩, ?_⟩
      · intro x q
        rw [hopt_iff, hb_iff]
        constructor
        · rintro ⟨hcdf, rfl⟩
          exact ⟨hcdf, rfl⟩
        · rintro ⟨hcdf, hqx⟩
          exact ⟨by rwa [hqx], hqx.symm⟩
      · intro x q _ y
        exact hs2_zero x q y
