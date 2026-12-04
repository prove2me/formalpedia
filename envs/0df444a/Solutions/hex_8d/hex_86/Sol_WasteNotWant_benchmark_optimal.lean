-- Prove2me | solution 1 for WasteNotWant.benchmark_optimal
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T21:45:54.187856+00:00
-- url     : https://prove2.me/submissions/e75d4805-8d1f-4771-8760-bfbfc395900d

import Mathlib
import Definitions.hex_b4.hex_6f.Def_WasteNotWant_Model

open MeasureTheory ProbabilityTheory WasteNotWant

namespace WasteNotWantBenchmarkAux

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

end WasteNotWantBenchmarkAux

open WasteNotWantBenchmarkAux

theorem solution (P : Params) {μ : Measure ℝ} {a b : ℝ} (hμ : IsMarketLaw μ a b) :
    (∀ x q : ℝ, IsBenchmarkOptimal P μ x q ↔
      cdf μ (q / (1 - P.pf)) = 1 - (P.cm + P.c) / P.pf ∧ x = q) ∧
    ∃ x q : ℝ, IsBenchmarkOptimal P μ x q := by
  have hk : 0 < 1 - P.pf := by linarith [P.pf_lt_one]
  have hpf : 0 < P.pf := by linarith [P.c_nonneg, P.cm_pos, P.c_add_cm_lt_pf]
  have hcm_c_pos : 0 < P.cm + P.c := by linarith [P.c_nonneg, P.cm_pos]
  set pB := 1 - (P.cm + P.c) / P.pf
  have hpB0 : 0 < pB := by
    have : (P.cm + P.c) / P.pf < 1 := (div_lt_one hpf).mpr (by linarith [P.c_add_cm_lt_pf])
    linarith
  have hpB1 : pB < 1 := by
    have : 0 < (P.cm + P.c) / P.pf := div_pos hcm_c_pos hpf
    linarith
  obtain ⟨zB, hzB, hzB_uniq⟩ := exists_unique_cdf_eq hμ hpB0 hpB1
  have hzB_mem : a < zB ∧ zB < b := mem_Ioo_of_cdf_mem_Ioo hμ zB (by linarith) (by linarith)
  set qB := (1 - P.pf) * zB
  have hqB_div : qB / (1 - P.pf) = zB := mul_div_cancel_left₀ zB hk.ne'
  have hqB_nonneg : 0 ≤ qB := mul_nonneg hk.le (le_trans hμ.a_nonneg hzB_mem.1.le)
  have hqB_feas : (qB, qB) ∈ feasibleDecisions := ⟨hqB_nonneg, le_refl qB⟩
  have hstrict : ∀ d ∈ feasibleDecisions, d ≠ (qB, qB) →
      benchmarkProfit P μ d.1 d.2 < benchmarkProfit P μ qB qB := by
    intro ⟨x, q⟩ ⟨hq0, hqx⟩ hne
    have h1 : benchmarkProfit P μ x q ≤ benchmarkProfit P μ q q := by
      unfold benchmarkProfit
      nlinarith [P.cm_pos]
    by_cases hqqB : q = qB
    · subst hqqB
      have hxq : qB < x := lt_of_le_of_ne hqx (fun h => hne (Prod.ext h.symm rfl))
      unfold benchmarkProfit
      dsimp only
      nlinarith [P.cm_pos]
    · have h2 := integral_min_sub_lt_of_ne hμ hk (hqB_div ▸ hzB_mem.1) (hqB_div ▸ hzB_mem.2) hqqB
      rw [hqB_div, hzB] at h2
      have h3 : 1 - pB = (P.cm + P.c) / P.pf := by ring
      rw [h3] at h2
      have h4 : P.pf * ((∫ y, min ((1 - P.pf) * y) q ∂μ) - (∫ y, min ((1 - P.pf) * y) qB ∂μ)) <
          (q - qB) * (P.cm + P.c) := by
        have := mul_lt_mul_of_pos_left h2 hpf
        have hrhs : P.pf * ((q - qB) * ((P.cm + P.c) / P.pf)) = (q - qB) * (P.cm + P.c) := by
          field_simp [hpf.ne']
        linarith
      have h5 : benchmarkProfit P μ q q < benchmarkProfit P μ qB qB := by
        unfold benchmarkProfit demand
        linarith
      linarith
  have hopt_qB : IsBenchmarkOptimal P μ qB qB := by
    refine ⟨hqB_feas, ?_⟩
    intro d hd
    by_cases heq : d = (qB, qB)
    · rw [heq]
      exact le_refl (benchmarkProfit P μ qB qB)
    · exact (hstrict d hd heq).le
  refine ⟨?_, qB, qB, hopt_qB⟩
  intro x q
  constructor
  · intro hopt
    by_contra hnot
    have hne : (x, q) ≠ (qB, qB) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact hnot ⟨by rw [hqB_div, hzB], rfl⟩
    have hlt := hstrict (x, q) hopt.1 hne
    have hge : benchmarkProfit P μ qB qB ≤ benchmarkProfit P μ x q := hopt.2 hqB_feas
    linarith
  · rintro ⟨hcdf, hxq⟩
    have hq_div : q / (1 - P.pf) = zB := hzB_uniq (q / (1 - P.pf)) hcdf
    have hqqB : q = qB := by
      have := congrArg (fun t => (1 - P.pf) * t) hq_div
      simpa [qB, mul_div_cancel₀ _ hk.ne'] using this
    rw [hxq, hqqB]
    exact hopt_qB
