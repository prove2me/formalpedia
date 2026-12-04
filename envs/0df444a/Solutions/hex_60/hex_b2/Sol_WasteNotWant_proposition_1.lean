-- Prove2me | solution 1 for WasteNotWant.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T21:46:54.734144+00:00
-- url     : https://prove2.me/submissions/c63f638e-91bc-45bd-90f2-1879f035cb72

import Mathlib
import Definitions.hex_b4.hex_6f.Def_WasteNotWant_Model
import Theorems.hex_8d.hex_86.Thm_WasteNotWant_benchmark_optimal
import Theorems.hex_70.hex_e8.Thm_WasteNotWant_lemma_1

open MeasureTheory ProbabilityTheory WasteNotWant

namespace WasteNotWantProp1Aux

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

lemma lt_of_cdf_lt {μ : Measure ℝ} {u v : ℝ} (h : cdf μ u < cdf μ v) : u < v := by
  by_contra hle
  push Not at hle
  have := (cdf μ).mono hle
  linarith

lemma le_of_cdf_le {μ : Measure ℝ} {a b u v : ℝ} (hμ : IsMarketLaw μ a b)
    (hu0 : 0 < cdf μ u) (hu1 : cdf μ u < 1)
    (hv0 : 0 < cdf μ v) (hv1 : cdf μ v < 1)
    (hle : cdf μ u ≤ cdf μ v) : u ≤ v := by
  have hu := mem_Ioo_of_cdf_mem_Ioo hμ u hu0 hu1
  have hv := mem_Ioo_of_cdf_mem_Ioo hμ v hv0 hv1
  by_contra hlt
  push Not at hlt
  have := cdf_strictMonoOn hμ ⟨hv.1.le, hv.2.le⟩ ⟨hu.1.le, hu.2.le⟩ hlt
  linarith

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

lemma c_pos_of_lt_threshold (P : Params) {δ : ℝ} (hδ : 0 < δ) (hlt : δ < threshold P) :
    0 < P.c := by
  by_contra hle
  push Not at hle
  have hc0 : P.c = 0 := le_antisymm hle P.c_nonneg
  have hth0 : threshold P = 0 := by simp [threshold, hc0]
  linarith

lemma pB_lt_p1 (P : Params) {δ : ℝ} (hlt : δ < threshold P) :
    1 - (P.cm + P.c) / P.pf < 1 - P.cm / (P.pf - P.c - δ) := by
  have hpf : 0 < P.pf := by linarith [P.c_nonneg, P.cm_pos, P.c_add_cm_lt_pf]
  have hcm_c : 0 < P.cm + P.c := by linarith [P.c_nonneg, P.cm_pos]
  have hdenom : 0 < P.pf - P.c - δ := by linarith [threshold_lt P, P.cm_pos]
  have hth : threshold P * (P.cm + P.c) = (P.pf - P.c - P.cm) * P.c := by
    unfold threshold
    field_simp [hcm_c.ne']
    ring
  have hmul : δ * (P.cm + P.c) < threshold P * (P.cm + P.c) :=
    mul_lt_mul_of_pos_right hlt hcm_c
  have hdiv : P.cm / (P.pf - P.c - δ) < (P.cm + P.c) / P.pf := by
    rw [div_lt_div_iff₀ hdenom hpf]
    nlinarith
  linarith

lemma p2_lt_pB (P : Params) {δ : ℝ} (hδ : 0 < δ) (hlt : δ < threshold P) :
    1 - P.c / (P.c + δ) < 1 - (P.cm + P.c) / P.pf := by
  have hpf : 0 < P.pf := by linarith [P.c_nonneg, P.cm_pos, P.c_add_cm_lt_pf]
  have hcm_c : 0 < P.cm + P.c := by linarith [P.c_nonneg, P.cm_pos]
  have hdenom : 0 < P.c + δ := by linarith [P.c_nonneg]
  have hth : threshold P * (P.cm + P.c) = (P.pf - P.c - P.cm) * P.c := by
    unfold threshold
    field_simp [hcm_c.ne']
    ring
  have hmul : δ * (P.cm + P.c) < threshold P * (P.cm + P.c) :=
    mul_lt_mul_of_pos_right hlt hcm_c
  have hdiv : (P.cm + P.c) / P.pf < P.c / (P.c + δ) := by
    rw [div_lt_div_iff₀ hpf hdenom]
    nlinarith
  linarith

end WasteNotWantProp1Aux

open WasteNotWantProp1Aux

theorem solution (P : Params) {μ : Measure ℝ} {a b : ℝ} (hμ : IsMarketLaw μ a b) :
    (∀ δ xQ qQ xB qB : ℝ, 0 < δ → IsQROptimal P μ δ xQ qQ → IsBenchmarkOptimal P μ xB qB →
      xB ≤ xQ ∧ qQ ≤ qB) ∧
    (∀ δ₁ δ₂ x₁ q₁ x₂ q₂ : ℝ, 0 < δ₁ → δ₁ ≤ δ₂ →
      IsQROptimal P μ δ₁ x₁ q₁ → IsQROptimal P μ δ₂ x₂ q₂ →
      x₂ ≤ x₁ ∧ q₁ ≤ q₂ ∧ (δ₁ < δ₂ → δ₁ < threshold P → x₂ < x₁ ∧ q₁ < q₂)) := by
  have hk : 0 < 1 - P.pf := by linarith [P.pf_lt_one]
  have hpf : 0 < P.pf := by linarith [P.c_nonneg, P.cm_pos, P.c_add_cm_lt_pf]
  have hcm_c : 0 < P.cm + P.c := by linarith [P.c_nonneg, P.cm_pos]
  have hpB0 : 0 < 1 - (P.cm + P.c) / P.pf := by
    have : (P.cm + P.c) / P.pf < 1 := (div_lt_one hpf).mpr (by linarith [P.c_add_cm_lt_pf])
    linarith
  have hpB1 : 1 - (P.cm + P.c) / P.pf < 1 := by
    have : 0 < (P.cm + P.c) / P.pf := div_pos hcm_c hpf
    linarith
  constructor
  · intro δ xQ qQ xB qB hδ hQR hB
    have hB_eq := ((benchmark_optimal P hμ).1 xB qB).mp hB
    have hcdfB_q : cdf μ (qB / (1 - P.pf)) = 1 - (P.cm + P.c) / P.pf := hB_eq.1
    have hcdfB_x : cdf μ (xB / (1 - P.pf)) = 1 - (P.cm + P.c) / P.pf := by rw [hB_eq.2, hcdfB_q]
    rcases lt_or_ge δ (threshold P) with hlt | hge
    · have hQR_eq := (((lemma_1 P hμ hδ).1 hlt).1 xQ qQ).mp hQR
      have hx_div : xB / (1 - P.pf) < xQ / (1 - P.pf) :=
        lt_of_cdf_lt (by rw [hcdfB_x, hQR_eq.1]; exact pB_lt_p1 P hlt)
      have hq_div : qQ / (1 - P.pf) < qB / (1 - P.pf) :=
        lt_of_cdf_lt (by rw [hQR_eq.2, hcdfB_q]; exact p2_lt_pB P hδ hlt)
      exact ⟨((div_lt_div_iff_of_pos_right hk).mp hx_div).le,
             ((div_lt_div_iff_of_pos_right hk).mp hq_div).le⟩
    · have hQR_eq := (((lemma_1 P hμ hδ).2 hge).1 xQ qQ).mp hQR
      have hx_eq : xB / (1 - P.pf) ≤ xQ / (1 - P.pf) :=
        le_of_cdf_le hμ (by rw [hcdfB_x]; exact hpB0) (by rw [hcdfB_x]; exact hpB1)
          (by rw [hQR_eq.1]; exact hpB0) (by rw [hQR_eq.1]; exact hpB1)
          (by rw [hcdfB_x, hQR_eq.1])
      have hq_eq : qQ / (1 - P.pf) ≤ qB / (1 - P.pf) :=
        le_of_cdf_le hμ (by rw [hQR_eq.2, hQR_eq.1]; exact hpB0) (by rw [hQR_eq.2, hQR_eq.1]; exact hpB1)
          (by rw [hcdfB_q]; exact hpB0) (by rw [hcdfB_q]; exact hpB1)
          (by rw [hQR_eq.2, hQR_eq.1, hcdfB_q])
      exact ⟨(div_le_div_iff_of_pos_right hk).mp hx_eq,
             (div_le_div_iff_of_pos_right hk).mp hq_eq⟩
  · intro δ₁ δ₂ x₁ q₁ x₂ q₂ hδ₁ hδ₁₂ hQR₁ hQR₂
    have hδ₂ : 0 < δ₂ := lt_of_lt_of_le hδ₁ hδ₁₂
    rcases lt_or_ge δ₁ (threshold P) with h1_lt | h1_ge
    · have hQR₁_eq := (((lemma_1 P hμ hδ₁).1 h1_lt).1 x₁ q₁).mp hQR₁
      have hc_pos : 0 < P.c := c_pos_of_lt_threshold P hδ₁ h1_lt
      have hd1 : 0 < P.pf - P.c - δ₁ := by linarith [threshold_lt P, P.cm_pos]
      have hp1_0 : 0 < 1 - P.cm / (P.pf - P.c - δ₁) := by
        have : P.cm / (P.pf - P.c - δ₁) < 1 := (div_lt_one hd1).mpr (by linarith [threshold_lt P])
        linarith
      have hp1_1 : 1 - P.cm / (P.pf - P.c - δ₁) < 1 := by
        have : 0 < P.cm / (P.pf - P.c - δ₁) := div_pos P.cm_pos hd1
        linarith
      have hp2_0 : 0 < 1 - P.c / (P.c + δ₁) := by
        have : P.c / (P.c + δ₁) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        linarith
      have hp2_1 : 1 - P.c / (P.c + δ₁) < 1 := by
        have : 0 < P.c / (P.c + δ₁) := div_pos hc_pos (by linarith)
        linarith
      rcases lt_or_ge δ₂ (threshold P) with h2_lt | h2_ge
      · have hQR₂_eq := (((lemma_1 P hμ hδ₂).1 h2_lt).1 x₂ q₂).mp hQR₂
        have hd2 : 0 < P.pf - P.c - δ₂ := by linarith [threshold_lt P, P.cm_pos]
        have hq1_0 : 0 < 1 - P.cm / (P.pf - P.c - δ₂) := by
          have : P.cm / (P.pf - P.c - δ₂) < 1 := (div_lt_one hd2).mpr (by linarith [threshold_lt P])
          linarith
        have hq1_1 : 1 - P.cm / (P.pf - P.c - δ₂) < 1 := by
          have : 0 < P.cm / (P.pf - P.c - δ₂) := div_pos P.cm_pos hd2
          linarith
        have hq2_0 : 0 < 1 - P.c / (P.c + δ₂) := by
          have : P.c / (P.c + δ₂) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          linarith
        have hq2_1 : 1 - P.c / (P.c + δ₂) < 1 := by
          have : 0 < P.c / (P.c + δ₂) := div_pos hc_pos (by linarith)
          linarith
        have hx_cdf_le : cdf μ (x₂ / (1 - P.pf)) ≤ cdf μ (x₁ / (1 - P.pf)) := by
          rw [hQR₂_eq.1, hQR₁_eq.1]
          have : P.cm / (P.pf - P.c - δ₁) ≤ P.cm / (P.pf - P.c - δ₂) :=
            div_le_div_of_nonneg_left P.cm_pos.le hd2 (by linarith)
          linarith
        have hq_cdf_le : cdf μ (q₁ / (1 - P.pf)) ≤ cdf μ (q₂ / (1 - P.pf)) := by
          rw [hQR₁_eq.2, hQR₂_eq.2]
          have : P.c / (P.c + δ₂) ≤ P.c / (P.c + δ₁) :=
            div_le_div_of_nonneg_left hc_pos.le (by linarith) (by linarith)
          linarith
        have hx_le : x₂ ≤ x₁ :=
          (div_le_div_iff_of_pos_right hk).mp
            (le_of_cdf_le hμ (by rw [hQR₂_eq.1]; exact hq1_0) (by rw [hQR₂_eq.1]; exact hq1_1)
              (by rw [hQR₁_eq.1]; exact hp1_0) (by rw [hQR₁_eq.1]; exact hp1_1) hx_cdf_le)
        have hq_le : q₁ ≤ q₂ :=
          (div_le_div_iff_of_pos_right hk).mp
            (le_of_cdf_le hμ (by rw [hQR₁_eq.2]; exact hp2_0) (by rw [hQR₁_eq.2]; exact hp2_1)
              (by rw [hQR₂_eq.2]; exact hq2_0) (by rw [hQR₂_eq.2]; exact hq2_1) hq_cdf_le)
        refine ⟨hx_le, hq_le, ?_⟩
        intro hlt _
        have hx_cdf_lt : cdf μ (x₂ / (1 - P.pf)) < cdf μ (x₁ / (1 - P.pf)) := by
          rw [hQR₂_eq.1, hQR₁_eq.1]
          have : P.cm / (P.pf - P.c - δ₁) < P.cm / (P.pf - P.c - δ₂) :=
            div_lt_div_of_pos_left P.cm_pos hd2 (by linarith)
          linarith
        have hq_cdf_lt : cdf μ (q₁ / (1 - P.pf)) < cdf μ (q₂ / (1 - P.pf)) := by
          rw [hQR₁_eq.2, hQR₂_eq.2]
          have : P.c / (P.c + δ₂) < P.c / (P.c + δ₁) :=
            div_lt_div_of_pos_left hc_pos (by linarith) (by linarith)
          linarith
        exact ⟨(div_lt_div_iff_of_pos_right hk).mp (lt_of_cdf_lt hx_cdf_lt),
               (div_lt_div_iff_of_pos_right hk).mp (lt_of_cdf_lt hq_cdf_lt)⟩
      · have hQR₂_eq := (((lemma_1 P hμ hδ₂).2 h2_ge).1 x₂ q₂).mp hQR₂
        have hx_lt : x₂ < x₁ :=
          (div_lt_div_iff_of_pos_right hk).mp
            (lt_of_cdf_lt (by rw [hQR₂_eq.1, hQR₁_eq.1]; exact pB_lt_p1 P h1_lt))
        have hq_lt : q₁ < q₂ :=
          (div_lt_div_iff_of_pos_right hk).mp
            (lt_of_cdf_lt (by rw [hQR₁_eq.2, hQR₂_eq.2, hQR₂_eq.1]; exact p2_lt_pB P hδ₁ h1_lt))
        exact ⟨hx_lt.le, hq_lt.le, fun _ _ => ⟨hx_lt, hq_lt⟩⟩
    · have h2_ge : threshold P ≤ δ₂ := le_trans h1_ge hδ₁₂
      have hQR₁_eq := (((lemma_1 P hμ hδ₁).2 h1_ge).1 x₁ q₁).mp hQR₁
      have hQR₂_eq := (((lemma_1 P hμ hδ₂).2 h2_ge).1 x₂ q₂).mp hQR₂
      have hx_le : x₂ ≤ x₁ :=
        (div_le_div_iff_of_pos_right hk).mp
          (le_of_cdf_le hμ (by rw [hQR₂_eq.1]; exact hpB0) (by rw [hQR₂_eq.1]; exact hpB1)
            (by rw [hQR₁_eq.1]; exact hpB0) (by rw [hQR₁_eq.1]; exact hpB1)
            (by rw [hQR₂_eq.1, hQR₁_eq.1]))
      have hq_le : q₁ ≤ q₂ :=
        (div_le_div_iff_of_pos_right hk).mp
          (le_of_cdf_le hμ (by rw [hQR₁_eq.2, hQR₁_eq.1]; exact hpB0)
            (by rw [hQR₁_eq.2, hQR₁_eq.1]; exact hpB1)
            (by rw [hQR₂_eq.2, hQR₂_eq.1]; exact hpB0)
            (by rw [hQR₂_eq.2, hQR₂_eq.1]; exact hpB1)
            (by rw [hQR₁_eq.2, hQR₁_eq.1, hQR₂_eq.2, hQR₂_eq.1]))
      exact ⟨hx_le, hq_le, fun _ hlt => absurd hlt (not_lt.mpr h1_ge)⟩
