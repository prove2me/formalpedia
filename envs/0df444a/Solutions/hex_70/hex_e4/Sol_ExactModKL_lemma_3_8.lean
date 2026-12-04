-- Prove2me | solution 1 for ExactModKL.lemma_3_8
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-03T23:07:35.156846+00:00
-- url     : https://prove2.me/submissions/72551654-6b75-44fb-a9c5-0e05eedb8cf5

import Mathlib
import Definitions.hex_e3.hex_e7.Def_ExactModKL_Ieta
import Definitions.hex_e8.hex_53.Def_ExactModKL_leftDeriv

open scoped ENNReal
open MeasureTheory Filter Topology
open ExactModKL

private lemma convex_Ieta (η : ℝ≥0∞) : Convex ℝ (Ieta η) := by
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  refine ⟨by nlinarith [hx.1, hy.1], ?_⟩
  have hle : a * x + b * y ≤ max x y := by
    calc a * x + b * y ≤ a * max x y + b * max x y := by
          gcongr
          · exact le_max_left x y
          · exact le_max_right x y
      _ = (a + b) * max x y := by ring
      _ = max x y := by rw [hab, one_mul]
  calc ENNReal.ofReal (a * x + b * y) ≤ ENNReal.ofReal (max x y) := ENNReal.ofReal_le_ofReal hle
    _ = max (ENNReal.ofReal x) (ENNReal.ofReal y) := ENNReal.ofReal_max x y
    _ < η := max_lt hx.2 hy.2

private lemma mem_interior_Ieta_38 {η : ℝ≥0∞} {s : ℝ} (hs : 0 < s) (hsη : ENNReal.ofReal s < η) :
    s ∈ interior (Ieta η) := by
  have hopen : IsOpen {x : ℝ | 0 < x ∧ ENNReal.ofReal x < η} :=
    isOpen_Ioi.inter (isOpen_lt ENNReal.continuous_ofReal continuous_const)
  have hsub : {x : ℝ | 0 < x ∧ ENNReal.ofReal x < η} ⊆ Ieta η :=
    fun x hx => ⟨hx.1.le, hx.2⟩
  exact interior_maximal hsub hopen ⟨hs, hsη⟩

private lemma integrableOn_Ioc_of_mem_Ieta {η : ℝ≥0∞} {h : ℝ → ℝ}
    (h_int : ∀ t : ℝ, 0 < t → ENNReal.ofReal t < η → IntegrableOn h (Set.Ioc 0 t))
    {t : ℝ} (ht : t ∈ Ieta η) : IntegrableOn h (Set.Ioc 0 t) := by
  rcases eq_or_lt_of_le ht.1 with rfl | hpos
  · simp
  · exact h_int t hpos ht.2

private lemma integral_sub_eq_Ioc {η : ℝ≥0∞} {h : ℝ → ℝ}
    (h_int : ∀ t : ℝ, 0 < t → ENNReal.ofReal t < η → IntegrableOn h (Set.Ioc 0 t))
    {a b : ℝ} (ha : a ∈ Ieta η) (hb : b ∈ Ieta η) (hab : a ≤ b) :
    (∫ s in Set.Ioc 0 b, h s) - (∫ s in Set.Ioc 0 a, h s) = ∫ s in Set.Ioc a b, h s := by
  have hint_b : IntegrableOn h (Set.Ioc 0 b) := integrableOn_Ioc_of_mem_Ieta h_int hb
  have hint_a : IntegrableOn h (Set.Ioc 0 a) :=
    hint_b.mono_set (Set.Ioc_subset_Ioc_right hab)
  have hint_ab : IntegrableOn h (Set.Ioc a b) :=
    hint_b.mono_set (Set.Ioc_subset_Ioc_left ha.1)
  have hunion : Set.Ioc 0 a ∪ Set.Ioc a b = Set.Ioc 0 b := Set.Ioc_union_Ioc_eq_Ioc ha.1 hab
  have hdisj : Disjoint (Set.Ioc 0 a) (Set.Ioc a b) := Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hadd : ∫ s in Set.Ioc 0 b, h s = (∫ s in Set.Ioc 0 a, h s) + ∫ s in Set.Ioc a b, h s := by
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hint_a hint_ab]
  linarith

private lemma lower_bound_Ioc {η : ℝ≥0∞} {h : ℝ → ℝ}
    (h_anti : AntitoneOn h {s | 0 < s ∧ ENNReal.ofReal s < η})
    (h_int : ∀ t : ℝ, 0 < t → ENNReal.ofReal t < η → IntegrableOn h (Set.Ioc 0 t))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbη : ENNReal.ofReal b < η) :
    (b - a) * h b ≤ ∫ s in Set.Ioc a b, h s := by
  have hbpos : 0 < b := lt_of_le_of_lt ha hab
  have hint_ab : IntegrableOn h (Set.Ioc a b) :=
    (h_int b hbpos hbη).mono_set (Set.Ioc_subset_Ioc_left ha)
  have hint_const : IntegrableOn (fun _ => h b) (Set.Ioc a b) :=
    integrableOn_const (by simp)
  have hle : ∫ _ in Set.Ioc a b, h b ≤ ∫ s in Set.Ioc a b, h s := by
    refine setIntegral_mono_on hint_const hint_ab measurableSet_Ioc fun s hs => ?_
    exact h_anti ⟨lt_of_le_of_lt ha hs.1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2) hbη⟩
      ⟨hbpos, hbη⟩ hs.2
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab.le] at hle
  exact hle

private lemma upper_bound_Ioc {η : ℝ≥0∞} {h : ℝ → ℝ}
    (h_anti : AntitoneOn h {s | 0 < s ∧ ENNReal.ofReal s < η})
    (h_int : ∀ t : ℝ, 0 < t → ENNReal.ofReal t < η → IntegrableOn h (Set.Ioc 0 t))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbη : ENNReal.ofReal b < η) :
    ∫ s in Set.Ioc a b, h s ≤ (b - a) * h a := by
  have hbpos : 0 < b := lt_of_lt_of_le ha hab
  have hint_ab : IntegrableOn h (Set.Ioc a b) :=
    (h_int b hbpos hbη).mono_set (Set.Ioc_subset_Ioc_left ha.le)
  have hint_const : IntegrableOn (fun _ => h a) (Set.Ioc a b) :=
    integrableOn_const (by simp)
  have hle : ∫ s in Set.Ioc a b, h s ≤ ∫ _ in Set.Ioc a b, h a := by
    refine setIntegral_mono_on hint_ab hint_const measurableSet_Ioc fun s hs => ?_
    exact h_anti ⟨ha, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hab) hbη⟩
      ⟨ha.trans hs.1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2) hbη⟩ hs.1.le
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab] at hle
  exact hle

theorem solution (η : ℝ≥0∞) (hη : 0 < η) (h : ℝ → ℝ)
    (h_nonneg : ∀ s : ℝ, 0 < s → ENNReal.ofReal s < η → 0 ≤ h s)
    (h_anti : AntitoneOn h {s | 0 < s ∧ ENNReal.ofReal s < η})
    (h_int : ∀ t : ℝ, 0 < t → ENNReal.ofReal t < η → IntegrableOn h (Set.Ioc 0 t)) :
    ConcaveOn ℝ (Ieta η) (fun t => ∫ s in Set.Ioc 0 t, h s) ∧
      MonotoneOn (fun t => ∫ s in Set.Ioc 0 t, h s) (Ieta η) ∧
      ContinuousWithinAt (fun t => ∫ s in Set.Ioc 0 t, h s) (Set.Ici 0) 0 ∧
      (∀ t : ℝ, 0 < t → ENNReal.ofReal t < η →
        h t ≤ leftDeriv (fun t => ∫ s in Set.Ioc 0 t, h s) t) ∧
      ((∀ s : ℝ, 0 < s → ENNReal.ofReal s < η → 0 < h s) →
        StrictMonoOn (fun t => ∫ s in Set.Ioc 0 t, h s) (Ieta η)) ∧
      (ContinuousOn h {s | 0 < s ∧ ENNReal.ofReal s < η} →
        ContDiffOn ℝ 1 (fun t => ∫ s in Set.Ioc 0 t, h s) {s | 0 < s ∧ ENNReal.ofReal s < η}) := by
  let Φ : ℝ → ℝ := fun t => ∫ s in Set.Ioc 0 t, h s
  -- Part 1: ConcaveOn ℝ (Ieta η) Φ
  have hconc : ConcaveOn ℝ (Ieta η) Φ := by
    refine ⟨convex_Ieta η, ?_⟩
    intro x hx y hy a b ha hb hab
    have aux : ∀ {x y a b : ℝ}, x ∈ Ieta η → y ∈ Ieta η → x ≤ y →
        0 ≤ a → 0 ≤ b → a + b = 1 → a * Φ x + b * Φ y ≤ Φ (a * x + b * y) := by
      intro x y a b hx hy hxy ha hb hab
      rcases eq_or_lt_of_le hxy with rfl | hxy_lt
      · have hcomb : a * x + b * x = x := by linear_combination x * hab
        rw [hcomb]
        linear_combination Φ x * hab
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simp
      rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1; simp
      set z := a * x + b * y
      have hz_mem : z ∈ Ieta η := convex_Ieta η hx hy ha hb hab
      have hxz : x < z := by
        dsimp [z]
        have : a * x + b * y - x = b * (y - x) := by linear_combination x * hab
        nlinarith
      have hzy : z < y := by
        dsimp [z]
        have : y - (a * x + b * y) = a * (y - x) := by linear_combination -y * hab
        nlinarith
      have hz_pos : 0 < z := lt_of_le_of_lt hx.1 hxz
      have h1 : (z - x) * h z ≤ Φ z - Φ x := by
        dsimp [Φ]
        rw [integral_sub_eq_Ioc h_int hx hz_mem hxz.le]
        exact lower_bound_Ioc h_anti h_int hx.1 hxz hz_mem.2
      have h2 : Φ y - Φ z ≤ (y - z) * h z := by
        dsimp [Φ]
        rw [integral_sub_eq_Ioc h_int hz_mem hy hzy.le]
        exact upper_bound_Ioc h_anti h_int hz_pos hzy.le hy.2
      have hbal : a * (z - x) = b * (y - z) := by
        dsimp [z]
        linear_combination (a * x + b * y) * hab
      have hmul1 : a * ((z - x) * h z) ≤ a * (Φ z - Φ x) :=
        mul_le_mul_of_nonneg_left h1 ha
      have hmul2 : b * (Φ y - Φ z) ≤ b * ((y - z) * h z) :=
        mul_le_mul_of_nonneg_left h2 hb
      have hEq1 : a * ((z - x) * h z) = b * ((y - z) * h z) := by
        rw [← mul_assoc, ← mul_assoc, hbal]
      have hcomb : b * (Φ y - Φ z) ≤ a * (Φ z - Φ x) := hmul2.trans (hEq1 ▸ hmul1)
      have hsumz : (a + b) * Φ z = Φ z := by rw [hab, one_mul]
      linarith
    rcases le_total x y with hxy | hyx
    · simpa [smul_eq_mul] using aux hx hy hxy ha hb hab
    · have h := aux hy hx hyx hb ha (by linarith)
      simpa [smul_eq_mul, add_comm] using h
  -- Part 2: MonotoneOn Φ (Ieta η)
  have hmono : MonotoneOn Φ (Ieta η) := by
    intro x hx y hy hxy
    have hdiff : Φ y - Φ x = ∫ s in Set.Ioc x y, h s :=
      integral_sub_eq_Ioc h_int hx hy hxy
    have hnn : 0 ≤ ∫ s in Set.Ioc x y, h s := by
      refine setIntegral_nonneg measurableSet_Ioc fun s hs => ?_
      exact h_nonneg s (lt_of_le_of_lt hx.1 hs.1)
        (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2) hy.2)
    linarith
  -- Part 3: ContinuousWithinAt Φ (Set.Ici 0) 0
  have hcont0 : ContinuousWithinAt Φ (Set.Ici 0) 0 := by
    obtain ⟨t₀, ht₀_pos, ht₀η⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧ ENNReal.ofReal t₀ < η := by
      by_cases htop : η = ⊤
      · exact ⟨1, one_pos, by simp [htop]⟩
      · refine ⟨η.toReal / 2, half_pos (ENNReal.toReal_pos hη.ne' htop), ?_⟩
        exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) htop).mpr
          (half_lt_self (ENNReal.toReal_pos hη.ne' htop))
    have hint_t₀ : IntegrableOn h (Set.uIcc 0 t₀) volume := by
      rw [Set.uIcc_of_le ht₀_pos.le, integrableOn_Icc_iff_integrableOn_Ioc]
      exact h_int t₀ ht₀_pos ht₀η
    have hcont_prim : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, h s) (Set.Icc 0 t₀) := by
      simpa [Set.uIcc_of_le ht₀_pos.le] using intervalIntegral.continuousOn_primitive_interval hint_t₀
    have hcont_at : ContinuousWithinAt (fun t => ∫ s in (0 : ℝ)..t, h s) (Set.Icc 0 t₀) 0 :=
      hcont_prim 0 ⟨le_rfl, ht₀_pos.le⟩
    have heq_ev : (fun t => ∫ s in (0 : ℝ)..t, h s) =ᶠ[𝓝[≥] 0] Φ := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact intervalIntegral.integral_of_le ht
    have hIcc_mem : Set.Icc 0 t₀ ∈ 𝓝[≥] (0 : ℝ) := Icc_mem_nhdsGE ht₀_pos
    have hcont_ge : ContinuousWithinAt (fun t => ∫ s in (0 : ℝ)..t, h s) (Set.Ici 0) 0 :=
      hcont_at.mono_of_mem_nhdsWithin hIcc_mem
    exact hcont_ge.congr_of_eventuallyEq heq_ev.symm (by simp [Φ])
  -- Part 4: h t ≤ leftDeriv Φ t for t ∈ (0, η)
  have hleft : ∀ t : ℝ, 0 < t → ENNReal.ofReal t < η → h t ≤ leftDeriv Φ t := by
    intro t ht htη
    have ht_int : t ∈ interior (Ieta η) := mem_interior_Ieta_38 ht htη
    have hd_neg : HasDerivWithinAt (-Φ) (derivWithin (-Φ) (Set.Iio t) t) (Set.Iio t) t :=
      hconc.neg.hasDerivWithinAt_leftDeriv_of_mem_interior ht_int
    have hd : HasDerivWithinAt Φ (-derivWithin (-Φ) (Set.Iio t) t) (Set.Iio t) t := by
      simpa using hd_neg.neg
    have hld_eq : leftDeriv Φ t = -derivWithin (-Φ) (Set.Iio t) t :=
      hd.derivWithin (uniqueDiffWithinAt_Iio t)
    have hd' : HasDerivWithinAt Φ (leftDeriv Φ t) (Set.Iio t) t := hld_eq ▸ hd
    have htend_slope : Tendsto (slope Φ t) (𝓝[<] t) (𝓝 (leftDeriv Φ t)) :=
      (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Iio).mp hd'
    refine ge_of_tendsto htend_slope ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs
    rw [slope_def_field]
    have hsub : Φ t - Φ s = ∫ r in Set.Ioc s t, h r :=
      integral_sub_eq_Ioc h_int ⟨hs.1.le, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2.le) htη⟩
        ⟨ht.le, htη⟩ hs.2.le
    have hlb : (t - s) * h t ≤ Φ t - Φ s := by
      rw [hsub]
      exact lower_bound_Ioc h_anti h_int hs.1.le hs.2 htη
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hdiv : h t ≤ (Φ t - Φ s) / (t - s) := (le_div_iff₀ hts).mpr (by linarith)
    have hEq : (Φ s - Φ t) / (s - t) = (Φ t - Φ s) / (t - s) := by
      rw [← neg_div_neg_eq]; ring_nf
    rwa [hEq]
  -- Part 5: positivity implies StrictMonoOn
  have hstrict : (∀ s : ℝ, 0 < s → ENNReal.ofReal s < η → 0 < h s) →
      StrictMonoOn Φ (Ieta η) := by
    intro hpos x hx y hy hxy
    have hy_pos : 0 < y := lt_of_le_of_lt hx.1 hxy
    have hsub : Φ y - Φ x = ∫ s in Set.Ioc x y, h s :=
      integral_sub_eq_Ioc h_int hx hy hxy.le
    have hlb : (y - x) * h y ≤ Φ y - Φ x := by
      rw [hsub]
      exact lower_bound_Ioc h_anti h_int hx.1 hxy hy.2
    have hmul_pos : 0 < (y - x) * h y := mul_pos (sub_pos.mpr hxy) (hpos y hy_pos hy.2)
    linarith
  -- Part 6: ContinuousOn h (0, η) → ContDiffOn ℝ 1 Φ (0, η)
  have hc1 : ContinuousOn h {s | 0 < s ∧ ENNReal.ofReal s < η} →
      ContDiffOn ℝ 1 Φ {s | 0 < s ∧ ENNReal.ofReal s < η} := by
    intro hcont
    set U : Set ℝ := {s | 0 < s ∧ ENNReal.ofReal s < η}
    have hU_open : IsOpen U :=
      isOpen_Ioi.inter (isOpen_lt ENNReal.continuous_ofReal continuous_const)
    have hderiv : ∀ x ∈ U, HasDerivAt Φ (h x) x := by
      intro x hx
      -- Find a small open interval (a, b) around x inside U
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open x hx
      set a := x - ε / 2
      set b := x + ε / 2
      have hax : a < x := by dsimp [a]; linarith
      have hxb : x < b := by dsimp [b]; linarith
      have haU : a ∈ U := hball (by simp [a, abs_of_pos hε]; linarith)
      have hbU : b ∈ U := hball (by simp [b, abs_of_pos hε]; linarith)
      have hIab_sub : Set.Icc a b ⊆ U := by
        intro s hs
        exact ⟨haU.1.trans_le hs.1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2) hbU.2⟩
      have hint_near : ∀ᶠ t in 𝓝 x, IntervalIntegrable h volume a t := by
        filter_upwards [Ioo_mem_nhds hax hxb] with t ht
        refine (hcont.mono ?_).intervalIntegrable
        rw [Set.uIcc_of_le ht.1.le]
        exact (Set.Icc_subset_Icc_right ht.2.le).trans hIab_sub
      have hmeas : StronglyMeasurableAtFilter h (𝓝 x) volume :=
        hcont.stronglyMeasurableAtFilter hU_open x hx
      have hftc : HasDerivAt (fun t => ∫ s in a..t, h s) (h x) x :=
        intervalIntegral.integral_hasDerivAt_right (hint_near.self_of_nhds) hmeas
          (hcont.continuousAt (hU_open.mem_nhds hx))
      have hftc' : HasDerivAt (fun t => Φ a + ∫ s in a..t, h s) (h x) x := by
        simpa using hftc.const_add (Φ a)
      refine hftc'.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hax hxb] with t ht
      have ht_mem : t ∈ Ieta η := ⟨(haU.1.trans ht.1).le, (hIab_sub ⟨ht.1.le, ht.2.le⟩).2⟩
      have ha_mem : a ∈ Ieta η := ⟨haU.1.le, haU.2⟩
      have hsub := integral_sub_eq_Ioc h_int ha_mem ht_mem ht.1.le
      rw [intervalIntegral.integral_of_le ht.1.le]
      linarith
    rw [contDiffOn_one_iff_derivWithin hU_open.uniqueDiffOn]
    refine ⟨fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt, ?_⟩
    refine hcont.congr fun x hx => ?_
    exact (hderiv x hx).hasDerivWithinAt.derivWithin (hU_open.uniqueDiffWithinAt hx)
  exact ⟨hconc, hmono, hcont0, hleft, hstrict, hc1⟩
