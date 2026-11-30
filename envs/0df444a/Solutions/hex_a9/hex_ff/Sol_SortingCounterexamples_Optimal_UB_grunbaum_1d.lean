-- Prove2me | solution 1 for SortingCounterexamples.Optimal.UB.grunbaum_1d
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:47:08.506893+00:00
-- url     : https://prove2.me/submissions/948def5d-80a4-4f8e-a6b6-82d90cb5d200

import Mathlib
import Definitions.hex_56.hex_18.Def_LogConcaveOn

open MeasureTheory

namespace F1

lemma tail_mean (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hint : Integrable (fun x : ℝ => x) ν) (β a : ℝ) (hβ : 0 < β)
    (h : ∀ s : ℝ, 0 < s → ν (Set.Ici (a + s)) ≤ ENNReal.ofReal (Real.exp (-β * s))) :
    ∫ x, x ∂ν ≤ a + 1 / β := by
  have hpos : ∀ x : ℝ, x ≤ a + max (x - a) 0 := fun x => by
    have := le_max_left (x - a) 0; linarith
  have hint2 : Integrable (fun x : ℝ => max (x - a) 0) ν :=
    ((hint.sub (integrable_const a)).sup (integrable_const 0))
  have h1 : ∫ x, x ∂ν ≤ ∫ x, (a + max (x - a) 0) ∂ν :=
    integral_mono hint ((integrable_const a).add hint2) hpos
  rw [integral_add (integrable_const a) hint2] at h1
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
  suffices h2 : ∫ x, max (x - a) 0 ∂ν ≤ 1 / β by linarith
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun x => max (x - a) 0)
    (Filter.Eventually.of_forall fun x => le_max_right _ _) hint2.aestronglyMeasurable]
  have hlc := lintegral_eq_lintegral_meas_lt ν (f := fun x => max (x - a) 0)
    (Filter.Eventually.of_forall fun x => le_max_right (x - a) 0) hint2.aemeasurable
  rw [hlc]
  have hb : ∫⁻ t in Set.Ioi (0:ℝ), ν {x : ℝ | t < max (x - a) 0} ≤
      ∫⁻ t in Set.Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-β * t)) := by
    apply setLIntegral_mono' measurableSet_Ioi
    intro t ht
    refine le_trans (measure_mono ?_) (h t ht)
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Set.mem_Ici]
    have : t < x - a := by
      rcases le_total (x - a) 0 with h' | h'
      · rw [max_eq_right h'] at hx; exact absurd hx (not_lt.2 (le_of_lt ht))
      · rwa [max_eq_left h'] at hx
    linarith
  have hexp : ∫⁻ t in Set.Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-β * t)) = ENNReal.ofReal (1 / β) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [integral_exp_mul_Ioi (by linarith) 0]; congr 1; simp
    · exact integrableOn_exp_mul_Ioi (by linarith) 0
    · exact Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le
  rw [hexp] at hb
  have hfin : ∫⁻ t in Set.Ioi (0:ℝ), ν {x : ℝ | t < max (x - a) 0} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_toReal hfin]
  exact hb
lemma mean_atom (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hint : Integrable (fun x : ℝ => x) ν) (h0 : ν (Set.Ioi (∫ x, x ∂ν)) = 0) :
    ν (Set.Ici (∫ x, x ∂ν)) = 1 := by
  set m := ∫ x, x ∂ν with hm
  have hae : ∀ᵐ x ∂ν, x ≤ m := by
    rw [ae_iff]; convert h0 using 2; ext x; simp
  have hnn : 0 ≤ᵐ[ν] fun x => m - x := by
    filter_upwards [hae] with x hx; simp only [Pi.zero_apply]; linarith
  have hi : Integrable (fun x : ℝ => m - x) ν := (integrable_const m).sub hint
  have hz : ∫ x, (m - x) ∂ν = 0 := by
    rw [integral_sub (integrable_const m) hint]; simp [← hm]
  have := (integral_eq_zero_iff_of_nonneg_ae hnn hi).1 hz
  have hae2 : ∀ᵐ x ∂ν, x ∈ Set.Ici m := by
    filter_upwards [this] with x hx
    simp only [Pi.zero_apply, sub_eq_zero] at hx
    simp [hx]
  have hc : ν (Set.Ici m)ᶜ = 0 := by
    rw [ae_iff] at hae2; exact hae2
  exact (prob_compl_eq_zero_iff measurableSet_Ici).1 hc

lemma chord (S : ℝ → ℝ) (hlc : ConvexOptimization.LogConcaveOn Set.univ S)
    (u m t : ℝ) (hum : u < m) (hmt : m < t) (hu : 0 < S u) (ht : 0 < S t) :
    (Real.log (S u) - Real.log (S m)) / (m - u) ≤ (Real.log (S m) - Real.log (S t)) / (t - m) := by
  have htu : 0 < t - u := by linarith
  set a := (t - m) / (t - u) with ha
  set b := (m - u) / (t - u) with hb
  have ha0 : 0 ≤ a := div_nonneg (by linarith) htu.le
  have hb0 : 0 ≤ b := div_nonneg (by linarith) htu.le
  have hab : a + b = 1 := by rw [ha, hb]; field_simp; ring
  have hcomb : a • u + b • t = m := by
    rw [smul_eq_mul, smul_eq_mul, ha, hb]; field_simp; ring
  have key := hlc.2 u (Set.mem_univ _) t (Set.mem_univ _) a b ha0 hb0 hab
  rw [hcomb] at key
  have hpos : 0 < S u ^ a * S t ^ b := mul_pos (Real.rpow_pos_of_pos hu _) (Real.rpow_pos_of_pos ht _)
  have hlog := Real.log_le_log hpos key
  rw [Real.log_mul (Real.rpow_pos_of_pos hu _).ne' (Real.rpow_pos_of_pos ht _).ne',
    Real.log_rpow hu, Real.log_rpow ht] at hlog
  have e1 : a * (t - u) = t - m := by rw [ha]; field_simp
  have e2 : b * (t - u) = m - u := by rw [hb]; field_simp
  have h3 : (t - m) * Real.log (S u) + (m - u) * Real.log (S t) ≤ (t - u) * Real.log (S m) := by
    have := mul_le_mul_of_nonneg_right hlog htu.le
    have e3 : (a * Real.log (S u) + b * Real.log (S t)) * (t - u) =
        (t - m) * Real.log (S u) + (m - u) * Real.log (S t) := by rw [← e1, ← e2]; ring
    linarith
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

end F1

open F1 in
theorem solution (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hint : Integrable (fun x : ℝ => x) ν)
    (hlc : ConvexOptimization.LogConcaveOn Set.univ (fun t : ℝ => (ν (Set.Ici t)).toReal)) :
    ENNReal.ofReal (Real.exp (-1)) ≤ ν (Set.Ici (∫ x, x ∂ν)) := by
  set m := ∫ x, x ∂ν with hm
  set S : ℝ → ℝ := fun t => (ν (Set.Ici t)).toReal with hS
  have hSm : ∀ t, ν (Set.Ici t) = ENNReal.ofReal (S t) := fun t => by
    simp [hS, ENNReal.ofReal_toReal (measure_ne_top ν _)]
  have hanti : ∀ u t, u ≤ t → S t ≤ S u := fun u t hut =>
    ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (Set.Ici_subset_Ici.2 hut))
  have hS0 : ∀ t, 0 ≤ S t := fun t => ENNReal.toReal_nonneg
  by_cases h0 : ν (Set.Ioi m) = 0
  · rw [mean_atom ν hint h0]; exact ENNReal.ofReal_le_one.2 (by
      rw [Real.exp_le_one_iff]; norm_num)
  -- some t0 > m with S t0 > 0
  obtain ⟨t0, hmt0, ht0⟩ : ∃ t0, m < t0 ∧ 0 < S t0 := by
    by_contra hcon
    push Not at hcon
    apply h0
    have hU : Set.Ioi m = ⋃ k : ℕ, Set.Ici (m + 1 / ((k:ℝ) + 1)) := by
      ext x; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ici]
      constructor
      · intro hx
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
        exact ⟨k, by linarith⟩
      · rintro ⟨k, hk⟩
        have : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
        linarith
    rw [hU]
    apply measure_iUnion_null
    intro k
    have h1 := hcon (m + 1 / ((k:ℝ) + 1)) (by
      have : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
      linarith)
    have h2 : S (m + 1 / ((k:ℝ) + 1)) = 0 := le_antisymm h1 (hS0 _)
    rw [hSm, h2, ENNReal.ofReal_zero]
  set q := S m with hqdef
  have hq0 : 0 < q := lt_of_lt_of_le ht0 (hanti m t0 hmt0.le)
  rw [hSm]
  by_contra hcon
  push Not at hcon
  have hq1 : q < Real.exp (-1) := by
    by_contra h'; push Not at h'; exact absurd (ENNReal.ofReal_le_ofReal h') (not_le.2 hcon)
  have hqlt1 : q < 1 := lt_trans hq1 (by rw [Real.exp_lt_one_iff]; norm_num)
  -- slopes
  set x : ℝ → ℝ := fun u => (Real.log (S u) - Real.log q) / (m - u) with hx
  set A := x '' Set.Iio m with hA
  have hbdd : BddAbove A := by
    refine ⟨(Real.log q - Real.log (S t0)) / (t0 - m), ?_⟩
    rintro y ⟨u, hu, rfl⟩
    exact chord S hlc u m t0 hu hmt0 (lt_of_lt_of_le hq0 (hanti u m (le_of_lt hu))) ht0
  have hne : A.Nonempty := ⟨x (m - 1), m - 1, by simp, rfl⟩
  set β := sSup A with hβ
  have hxle : ∀ u, u < m → x u ≤ β := fun u hu => le_csSup hbdd ⟨u, hu, rfl⟩
  have hβ0 : 0 ≤ β := by
    refine le_trans ?_ (hxle (m - 1) (by linarith))
    apply div_nonneg _ (by linarith)
    have := Real.log_le_log hq0 (hanti (m - 1) m (by linarith))
    linarith
  have hright : ∀ t, m < t → 0 < S t → Real.log (S t) ≤ Real.log q - β * (t - m) := by
    intro t hmt ht
    have : β ≤ (Real.log q - Real.log (S t)) / (t - m) := by
      apply csSup_le hne
      rintro y ⟨u, hu, rfl⟩
      exact chord S hlc u m t hu hmt (lt_of_lt_of_le hq0 (hanti u m (le_of_lt hu))) ht
    rw [le_div_iff₀ (by linarith)] at this
    linarith
  have hleft : ∀ u, u < m → Real.log (S u) ≤ Real.log q + β * (m - u) := by
    intro u hu
    have := hxle u hu
    rw [hx] at this
    simp only at this
    rw [div_le_iff₀ (by linarith)] at this
    linarith
  have hbound : ∀ t, S t ≤ q * Real.exp (-β * (t - m)) := by
    intro t
    rcases lt_trichotomy t m with htm | htm | htm
    · have hpos : 0 < S t := lt_of_lt_of_le hq0 (hanti t m htm.le)
      rw [← Real.exp_log hpos, ← Real.exp_log hq0, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have := hleft t htm; nlinarith
    · subst htm; rw [sub_self, mul_zero, Real.exp_zero, mul_one]
    · rcases (hS0 t).lt_or_eq with hpos | hz
      · rw [← Real.exp_log hpos, ← Real.exp_log hq0, ← Real.exp_add]
        apply Real.exp_le_exp.2
        have := hright t htm hpos; nlinarith
      · rw [← hz]; positivity
  have hβpos : 0 < β := by
    rcases hβ0.lt_or_eq with h | h
    · exact h
    exfalso
    have hall : ∀ t, S t ≤ q := fun t => by have := hbound t; rw [← h] at this; simpa using this
    -- ν (Ici (-k)) → 1
    have hmono : Monotone fun k : ℕ => Set.Ici (-(k:ℝ)) := by
      intro a b hab; apply Set.Ici_subset_Ici.2; simp only [neg_le_neg_iff]; exact_mod_cast hab
    have hU : (⋃ k : ℕ, Set.Ici (-(k:ℝ))) = Set.univ := by
      ext y; simp only [Set.mem_iUnion, Set.mem_Ici, Set.mem_univ, iff_true]
      obtain ⟨k, hk⟩ := exists_nat_ge (-y)
      exact ⟨k, by linarith⟩
    have ht := tendsto_measure_iUnion_atTop (μ := ν) hmono
    rw [hU, measure_univ] at ht
    have hev := ht.eventually (lt_mem_nhds (show ENNReal.ofReal q < 1 from by
      rw [ENNReal.ofReal_lt_one]; exact hqlt1))
    obtain ⟨k, hk⟩ := hev.exists
    simp only [Function.comp_apply] at hk
    rw [hSm] at hk
    exact absurd (ENNReal.ofReal_lt_ofReal_iff'.1 hk).1 (not_lt.2 (hall _))
  -- apply the tail-mean lemma
  have htail := tail_mean ν hint β (m + Real.log q / β) hβpos (by
    intro s hs
    rw [hSm]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans (hbound _) (le_of_eq ?_)
    have : -β * (m + Real.log q / β + s - m) = -Real.log q + (-β * s) := by
      field_simp; ring
    rw [this, Real.exp_add, Real.exp_neg, Real.exp_log hq0]
    field_simp)
  rw [← hm] at htail
  have : 0 ≤ (Real.log q + 1) / β := by
    have : m + Real.log q / β + 1 / β = m + (Real.log q + 1) / β := by ring
    linarith
  have hl : -1 ≤ Real.log q := by
    have := (div_nonneg_iff.1 this)
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith
  have : Real.exp (-1) ≤ q := by
    rw [← Real.exp_log hq0]; exact Real.exp_le_exp.2 hl
  linarith
