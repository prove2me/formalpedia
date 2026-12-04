-- Prove2me | solution 1 for LemonsPoA.TwoSided.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:01:30.047075+00:00
-- url     : https://prove2.me/submissions/72e0d4a6-004f-449f-a98a-7d1575df2649

import Mathlib
import Definitions.hex_56.hex_18.Def_LogConcaveOn
import Definitions.hex_1c.hex_6e.Def_LemonsPoA_TwoSided_Monopoly

open MeasureTheory Set Filter Topology

namespace LemonsPoA34

lemma int_bound (T : ℝ → ℝ) (hT0 : ∀ s, 0 ≤ T s) (p s0 c a b : ℝ) (hp : 0 ≤ p) (hs0 : 0 ≤ s0)
    (hc : 0 < c) (ha : 0 ≤ a) (hab : a ≤ b)
    (h1 : ∀ s, 0 < s → T s ≤ p)
    (h2 : ∀ s, s0 < s → s ∉ Ioo a b → T s ≤ p * Real.exp (-c * (s - s0))) :
    ∫ s in Ioi 0, T s ≤ p * s0 + p / c + p * (b - a) := by
  set g1 : ℝ → ℝ := (Ioc 0 s0).indicator (fun _ => p) with hg1
  set g2 : ℝ → ℝ := (Ioi s0).indicator (fun s => p * Real.exp (-c * (s - s0))) with hg2
  set g3 : ℝ → ℝ := (Ioo a b).indicator (fun _ => p) with hg3
  have hexp : (fun s => p * Real.exp (-c * (s - s0))) =
      fun s => (p * Real.exp (c * s0)) * Real.exp (-c * s) := by
    funext s; rw [mul_assoc, ← Real.exp_add]; ring_nf
  have i1 : Integrable g1 (volume.restrict (Ioi 0)) :=
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc).restrict
  have i2 : Integrable g2 (volume.restrict (Ioi 0)) := by
    have h : IntegrableOn (fun s => p * Real.exp (-c * (s - s0))) (Ioi s0) := by
      rw [hexp]; exact (exp_neg_integrableOn_Ioi s0 hc).const_mul _
    exact (h.integrable_indicator measurableSet_Ioi).restrict
  have i3 : Integrable g3 (volume.restrict (Ioi 0)) :=
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo).restrict
  have e1 : ∫ s in Ioi 0, g1 s = p * s0 := by
    rw [hg1, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.2 Set.Ioc_subset_Ioi_self, setIntegral_const,
      Real.volume_real_Ioc_of_le hs0, smul_eq_mul]
    ring
  have e2 : ∫ s in Ioi 0, g2 s = p / c := by
    rw [hg2, setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.2 (Set.Ioi_subset_Ioi hs0), hexp, integral_const_mul,
      integral_exp_mul_Ioi (by linarith) s0]
    have : Real.exp (c * s0) * Real.exp (-c * s0) = 1 := by
      rw [← Real.exp_add]; simp
    rw [neg_div_neg_eq, mul_assoc, ← mul_div_assoc, this]
    ring
  have e3 : ∫ s in Ioi 0, g3 s = p * (b - a) := by
    rw [hg3, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.2 (Set.Ioo_subset_Ioi_self.trans (Set.Ioi_subset_Ioi ha)),
      setIntegral_const, Real.volume_real_Ioo_of_le hab, smul_eq_mul]
    ring
  calc ∫ s in Ioi 0, T s ≤ ∫ s in Ioi 0, (g1 s + g2 s + g3 s) := by
        refine integral_mono_of_nonneg (Eventually.of_forall hT0) ((i1.add i2).add i3) ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi (fun s hs => ?_)
        have hs : 0 < s := hs
        have n1 : 0 ≤ g1 s := Set.indicator_nonneg (fun _ _ => hp) s
        have n2 : 0 ≤ g2 s := Set.indicator_nonneg (fun _ _ => by positivity) s
        have n3 : 0 ≤ g3 s := Set.indicator_nonneg (fun _ _ => hp) s
        by_cases hs3 : s ∈ Ioo a b
        · have : g3 s = p := Set.indicator_of_mem hs3 _
          linarith [h1 s hs]
        · by_cases hss : s ≤ s0
          · have : g1 s = p := Set.indicator_of_mem (show s ∈ Ioc 0 s0 from ⟨hs, hss⟩) _
            linarith [h1 s hs]
          · push Not at hss
            have : g2 s = p * Real.exp (-c * (s - s0)) := Set.indicator_of_mem hss _
            linarith [h2 s hss hs3]
    _ = p * s0 + p / c + p * (b - a) := by
        have := integral_add (i1.add i2) i3
        have h12 := integral_add i1 i2
        simp only [Pi.add_apply] at this h12
        rw [this, h12, e1, e2, e3]


lemma lc_log (T : ℝ → ℝ)
    (hlc : ∀ x y a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → T x ^ a * T y ^ b ≤ T (a * x + b * y))
    {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hx : 0 < T x) (hy : 0 < T y) :
    a * Real.log (T x) + b * Real.log (T y) ≤ Real.log (T (a * x + b * y)) := by
  have h := hlc x y a b ha hb hab
  have hxa := Real.rpow_pos_of_pos hx a
  have hyb := Real.rpow_pos_of_pos hy b
  have := Real.log_le_log (mul_pos hxa hyb) h
  rwa [Real.log_mul hxa.ne' hyb.ne', Real.log_rpow hx, Real.log_rpow hy] at this

lemma claim (T : ℝ → ℝ) (hT0 : ∀ s, 0 ≤ T s) (hanti : Antitone T)
    (hlc : ∀ x y a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → T x ^ a * T y ^ b ≤ T (a * x + b * y))
    (p m : ℝ) (hp : 0 < p) (hpd : T 0 = p) (hm : 0 < m)
    (hI : ∫ s in Ioi 0, T s = p * m) (t0 : ℝ) (ht0 : 0 < t0) (ht0m : t0 < m) :
    p * Real.exp (-t0 / m) ≤ T t0 := by
  by_contra hlt
  push Not at hlt
  have h1 : ∀ s, 0 < s → T s ≤ p := fun s hs => hpd ▸ hanti hs.le
  rcases (hT0 t0).eq_or_lt with hB | hB
  · have hmt : 0 < m - t0 := by linarith
    have := int_bound T hT0 p t0 (2 / (m - t0)) t0 t0 hp.le ht0.le (by positivity) ht0.le le_rfl h1
      (fun s hs _ => by
        have : T s ≤ T t0 := hanti hs.le
        rw [← hB] at this
        exact this.trans (by positivity))
    rw [hI] at this
    have e : p / (2 / (m - t0)) = p * (m - t0) / 2 := by field_simp
    rw [e] at this
    nlinarith
  · set B := T t0 with hBd
    set a := Real.log p - Real.log B with had
    have ha : t0 / m < a := by
      have := Real.log_lt_log hB hlt
      rw [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp] at this
      have : t0 / m = -(-t0 / m) := by ring
      linarith
    have ha0 : 0 < a := (div_pos ht0 hm).trans ha
    have hta : t0 / a < m := by
      rw [div_lt_iff₀ ha0]
      rw [div_lt_iff₀ hm] at ha
      linarith
    set M := max t0 (t0 / a) with hMd
    have hM : M < m := max_lt ht0m hta
    set ε := min (t0 / 2) ((m - M) / 2) with hεd
    have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
    have hεt : ε < t0 := (min_le_left _ _).trans_lt (by linarith)
    have hεM : ε < m - M := (min_le_right _ _).trans_lt (by linarith)
    set A := T (t0 - ε) with hAd
    have hBA : B ≤ A := hanti (by linarith)
    have hA : 0 < A := hB.trans_le hBA
    set c := (Real.log A - Real.log B) / ε with hcd
    have hcε : c * ε = Real.log A - Real.log B := by rw [hcd]; field_simp
    -- chord through (0, p) and (t0, B)
    have F1 : a ≤ c * t0 := by
      have := lc_log T hlc (x := 0) (y := t0) (a := ε / t0) (b := 1 - ε / t0)
        (by positivity) (by rw [sub_nonneg, div_le_one ht0]; linarith) (by ring)
        (hpd ▸ hp) hB
      have hpt : ε / t0 * 0 + (1 - ε / t0) * t0 = t0 - ε := by field_simp; ring
      rw [hpt, hpd] at this
      have h2 : ε / t0 * (Real.log p - Real.log B) ≤ Real.log A - Real.log B := by linarith
      rw [← hcε] at h2
      have h3 : ε * a ≤ c * ε * t0 := by
        have := mul_le_mul_of_nonneg_left h2 ht0.le
        rw [← had] at this
        calc ε * a = t0 * (ε / t0 * a) := by field_simp
          _ ≤ t0 * (c * ε) := this
          _ = c * ε * t0 := by ring
      nlinarith
    have hc : 0 < c := by
      by_contra hc
      push Not at hc
      nlinarith
    -- supporting line through (t0 - ε, A) and (t0, B)
    have F : ∀ s, 0 < s → s ∉ Ioo (t0 - ε) t0 → 0 < T s →
        Real.log (T s) ≤ Real.log B - c * (s - t0) := by
      intro s hs hsI hTs
      rcases le_or_gt t0 s with hst | hst
      · set D := s - t0 + ε with hD
        have hDp : 0 < D := by linarith
        have := lc_log T hlc (x := t0 - ε) (y := s) (a := (s - t0) / D) (b := ε / D)
          (div_nonneg (by linarith) hDp.le) (by positivity) (by field_simp; ring) hA hTs
        have hpt : (s - t0) / D * (t0 - ε) + ε / D * s = t0 := by field_simp; ring
        rw [hpt] at this
        have h2 : (s - t0) * Real.log A + ε * Real.log (T s) ≤ D * Real.log B := by
          have e : (s - t0) / D * Real.log A + ε / D * Real.log (T s) =
              ((s - t0) * Real.log A + ε * Real.log (T s)) / D := by field_simp
          rw [e, div_le_iff₀ hDp] at this
          linarith
        have h3 : ε * Real.log (T s) ≤ ε * (Real.log B - c * (s - t0)) := by
          have : ε * (Real.log B - c * (s - t0)) = ε * Real.log B - (s - t0) * (c * ε) := by ring
          rw [this, hcε]
          nlinarith
        exact le_of_mul_le_mul_left h3 hε0
      · have hs2 : s ≤ t0 - ε := by
          by_contra h
          exact hsI ⟨by linarith, hst⟩
        set D := t0 - s with hD
        have hDp : 0 < D := by linarith
        have := lc_log T hlc (x := s) (y := t0) (a := ε / D) (b := (t0 - ε - s) / D)
          (by positivity) (div_nonneg (by linarith) hDp.le) (by field_simp; ring) hTs hB
        have hpt : ε / D * s + (t0 - ε - s) / D * t0 = t0 - ε := by field_simp; ring
        rw [hpt] at this
        have h2 : ε * Real.log (T s) + (t0 - ε - s) * Real.log B ≤ D * Real.log A := by
          have e : ε / D * Real.log (T s) + (t0 - ε - s) / D * Real.log B =
              (ε * Real.log (T s) + (t0 - ε - s) * Real.log B) / D := by field_simp
          rw [e, div_le_iff₀ hDp] at this
          linarith
        have h3 : ε * Real.log (T s) ≤ ε * (Real.log B - c * (s - t0)) := by
          have : ε * (Real.log B - c * (s - t0)) = ε * Real.log B + (t0 - s) * (c * ε) := by ring
          rw [this, hcε]
          nlinarith
        exact le_of_mul_le_mul_left h3 hε0
    set s0 := t0 - a / c with hs0d
    have hac : a / c ≤ t0 := by rw [div_le_iff₀ hc]; linarith
    have hs0 : 0 ≤ s0 := by linarith
    have := int_bound T hT0 p s0 c (t0 - ε) t0 hp.le hs0 hc (by linarith) (by linarith) h1
      (fun s hs hsI => by
        have hs' : 0 < s := hs0.trans_lt hs
        rcases (hT0 s).eq_or_lt with h0 | h0
        · rw [← h0]; positivity
        · have hl := F s hs' hsI h0
          have e : Real.log B - c * (s - t0) = Real.log p + -c * (s - s0) := by
            rw [hs0d, had]; field_simp; ring
          rw [e] at hl
          calc T s = Real.exp (Real.log (T s)) := (Real.exp_log h0).symm
            _ ≤ Real.exp (Real.log p + -c * (s - s0)) := Real.exp_le_exp.2 hl
            _ = p * Real.exp (-c * (s - s0)) := by rw [Real.exp_add, Real.exp_log hp])
    rw [hI] at this
    have hsum : s0 + 1 / c ≤ M := by
      rcases le_or_gt 1 a with h | h
      · have : (a - 1) / c ≥ 0 := div_nonneg (by linarith) hc.le
        have e : s0 + 1 / c = t0 - (a - 1) / c := by rw [hs0d]; ring
        rw [e]
        exact (by linarith : t0 - (a - 1) / c ≤ t0).trans (le_max_left _ _)
      · have h1c : 1 / c ≤ t0 / a := by
          rw [div_le_div_iff₀ hc ha0]; linarith
        have e : s0 + 1 / c = t0 + (1 - a) * (1 / c) := by rw [hs0d]; ring
        have e2 : t0 / a = t0 + (1 - a) * (t0 / a) := by field_simp; ring
        rw [e]
        refine le_trans ?_ (le_max_right _ _)
        rw [e2]
        nlinarith
    have : p * s0 + p / c + p * (t0 - (t0 - ε)) = p * (s0 + 1 / c + ε) := by ring
    nlinarith


lemma key (T : ℝ → ℝ) (hT0 : ∀ s, 0 ≤ T s) (hanti : Antitone T)
    (hlc : ∀ x y a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → T x ^ a * T y ^ b ≤ T (a * x + b * y))
    (U : ℝ) (hU : ∀ s, 0 < s → s * T s ≤ U) (hU0 : 0 ≤ U) :
    ∫ s in Ioi 0, T s ≤ Real.exp 1 * U := by
  set I := ∫ s in Ioi 0, T s with hId
  rcases le_or_gt I 0 with hI | hI
  · nlinarith [Real.exp_pos 1]
  set p := T 0 with hpd
  have hp : 0 < p := by
    rcases (hT0 0).eq_or_lt with h | h
    · exfalso
      have := int_bound T hT0 0 0 1 0 0 le_rfl le_rfl one_pos le_rfl le_rfl
        (fun s hs => h ▸ hanti hs.le) (fun s hs _ => by simpa [← h] using hanti hs.le)
      simp at this
      linarith
    · exact h
  set m := I / p with hmd
  have hm : 0 < m := div_pos hI hp
  have hIm : I = p * m := by rw [hmd]; field_simp
  have hcl : ∀ t ∈ Ioo 0 m, t * (p * Real.exp (-t / m)) ≤ U := fun t ht =>
    (mul_le_mul_of_nonneg_left (claim T hT0 hanti hlc p m hp rfl hm (hId ▸ hIm) t ht.1 ht.2)
      ht.1.le).trans (hU t ht.1)
  have hcont : Continuous fun t => t * (p * Real.exp (-t / m)) := by fun_prop
  have hlim : m * (p * Real.exp (-m / m)) ≤ U :=
    le_of_tendsto ((hcont.tendsto m).mono_left nhdsWithin_le_nhds)
      (eventually_of_mem (Ioo_mem_nhdsLT hm) hcl)
  rw [neg_div, div_self hm.ne'] at hlim
  have e : I = Real.exp 1 * (m * (p * Real.exp (-1))) := by
    rw [hIm, Real.exp_neg]; field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left hlim (Real.exp_pos 1).le

end LemonsPoA34

open LemonsPoA.TwoSided in
theorem solution (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : Integrable id ν)
    (hlc : ConvexOptimization.LogConcaveOn Set.univ (survival ν)) (k : ℝ) :
    1 / Real.exp 1 * ∫ t, max (t - k) 0 ∂ν ≤ u ν k := by
  set T : ℝ → ℝ := fun s => survival ν (k + s) with hTd
  have hT0 : ∀ s, 0 ≤ T s := fun s => ENNReal.toReal_nonneg
  have hanti : Antitone T := fun x y hxy =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Ioi_subset_Ioi (by linarith)))
  have hlcT : ∀ x y a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      T x ^ a * T y ^ b ≤ T (a * x + b * y) := by
    intro x y a b ha hb hab
    have h := hlc.2 (k + x) trivial (k + y) trivial a b ha hb hab
    have e : a • (k + x) + b • (k + y) = k + (a * x + b * y) := by
      simp only [smul_eq_mul]; linear_combination k * hab
    rwa [e] at h
  have hfi : Integrable (fun t => max (t - k) 0) ν :=
    (hν.sub (integrable_const k)).sup (integrable_const 0)
  set E := ∫ t, max (t - k) 0 ∂ν with hEd
  have hmem : ∀ s, 0 < s → s * T s ∈ (fun q => (q - k) * survival ν q) '' Set.Ioi k :=
    fun s hs => ⟨k + s, by simp [hs], by simp [hTd]⟩
  have hbdd : BddAbove ((fun q => (q - k) * survival ν q) '' Set.Ioi k) := by
    refine ⟨E, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    have hq : k < q := hq
    have hM := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall
      (fun t => le_max_right (t - k) 0)) hfi (q - k)
    refine le_trans ?_ hM
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    refine measureReal_mono (fun t ht => ?_)
    have ht : q < t := ht
    show q - k ≤ max (t - k) 0
    exact le_max_of_le_left (by linarith)
  have hU : ∀ s, 0 < s → s * T s ≤ u ν k := fun s hs => le_csSup hbdd (hmem s hs)
  have hU0 : 0 ≤ u ν k := by
    refine Real.sSup_nonneg (fun _ ⟨q, hq, h⟩ => ?_)
    rw [← h]
    have hq : k < q := hq
    exact mul_nonneg (by linarith) ENNReal.toReal_nonneg
  have hlayer : E = ∫ s in Ioi 0, T s := by
    rw [hEd, hfi.integral_eq_integral_meas_lt (Eventually.of_forall
      (fun t => le_max_right (t - k) 0))]
    refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
    have hs : 0 < s := hs
    have : {a : ℝ | s < max (a - k) 0} = Set.Ioi (k + s) := by
      ext a
      simp only [Set.mem_Ioi, lt_max_iff]
      constructor
      · rintro (h | h) <;> linarith
      · intro h; left; linarith
    rw [this]
    rfl
  have hkey := LemonsPoA34.key T hT0 hanti hlcT (u ν k) hU hU0
  rw [← hlayer] at hkey
  rw [one_div, inv_mul_le_iff₀ (Real.exp_pos 1)]
  exact hkey
