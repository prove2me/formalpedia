-- Prove2me | solution 1 for AnonPricingLarge.top_weight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:43:38.553695+00:00
-- url     : https://prove2.me/submissions/ef5b7ebe-c165-42b2-b646-15b1b1584b60

import Definitions.hex_81.hex_7b.Def_AnonPricingLarge_IsValueLaw
open AnonPricingLarge MeasureTheory Set Filter Topology
noncomputable section

private lemma tail_lim (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) (d : ℕ → ℝ)
    (hd : Tendsto d atTop (𝓝 0)) (hp : ∀ n, 0 < d n) :
    Tendsto (fun n => μ.real (Ioi (c+d n))) atTop (𝓝 (μ.real (Ioi c))) ∧
    Tendsto (fun n => μ.real (Ioi (c-d n))) atTop (𝓝 (μ.real (Ici c))) := by
  have allS (s : ℕ → Set ℝ) (e : Set ℝ) (hs : ∀ n, MeasurableSet (s n)) (he : MeasurableSet e)
      (hmem : ∀ t : ℝ, ∀ᶠ n in atTop, t ∈ s n ↔ t ∈ e) :
      Tendsto (fun n => μ.real (s n)) atTop (𝓝 (μ.real e)) := by
    have hi : Tendsto (fun n => ∫ t, (s n).indicator (fun _ => (1:ℝ)) t ∂μ) atTop
        (𝓝 (∫ t, e.indicator (fun _ => (1:ℝ)) t ∂μ)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      · intro n; exact (measurable_const.indicator (hs n)).aestronglyMeasurable
      · exact integrable_const _
      · intro n; exact .of_forall (fun t => by by_cases h : t ∈ s n <;> simp [h])
      · apply Filter.Eventually.of_forall; intro t
        apply tendsto_const_nhds.congr'
        filter_upwards [hmem t] with n h
        by_cases ht : t ∈ e <;> simp [Set.indicator,h,ht]
    simpa [integral_indicator_const _ (hs _),integral_indicator_const _ he,smul_eq_mul] using hi
  constructor
  · apply allS _ _ (fun _ => measurableSet_Ioi) measurableSet_Ioi
    intro t; by_cases h : c < t
    · filter_upwards [hd.eventually_lt_const (show 0 < t-c by linarith)] with n hn; simp [h,show c+d n < t by linarith]
    · exact .of_forall fun n => by simp [h,show ¬ c+d n < t by linarith [hp n]]
  · apply allS _ _ (fun _ => measurableSet_Ioi) measurableSet_Ici
    intro t; by_cases h : c ≤ t
    · exact .of_forall fun n => by simp [h,show c-d n < t by linarith [hp n]]
    · filter_upwards [hd.eventually_lt_const (show 0 < c-t by linarith)] with n hn; simp [h,show ¬ c-d n < t by linarith]

private lemma cutoff (μ : Measure ℝ) [IsProbabilityMeasure μ] (hv : IsValueLaw μ) (p : ℝ) (hp : 0 < p) :
    ∃ c : ℝ, 0 ≤ c ∧ μ.real (Ioi c) ≤ p ∧ (p ≤ 1 → p ≤ μ.real (Ici c)) := by
  let s := {x : ℝ | 0 ≤ x ∧ μ.real (Ioi x) ≤ p}
  have ht : Tendsto (fun n : ℕ => μ.real (Ioi (n:ℝ))) atTop (𝓝 0) := by
    simpa [smul_eq_mul] using (tendsto_integral_Ioi_zero (μ:=μ) (f:=fun _ => (1:ℝ)) tendsto_natCast_atTop_atTop)
  obtain ⟨N,hN⟩ := (ht.eventually_lt_const hp).exists
  have hn : s.Nonempty := ⟨N,N.cast_nonneg,hN.le⟩
  have hb : BddBelow s := ⟨0,fun x hx => hx.1⟩
  let c := sInf s
  have hc : 0 ≤ c := le_csInf hn (fun x hx => hx.1)
  let d (n : ℕ) := 1/((n:ℝ)+1)
  have hdp n : 0 < d n := by dsimp [d]; positivity
  obtain ⟨hr,hl⟩ := tail_lim μ c d tendsto_one_div_add_atTop_nhds_zero_nat hdp
  refine ⟨c,hc,le_of_tendsto' hr (fun n => ?_),fun h1 => ge_of_tendsto' hl (fun n => ?_)⟩
  · obtain ⟨x,hx,hxc⟩ := exists_lt_of_csInf_lt hn (show c < c+d n by linarith [hdp n])
    exact (measureReal_mono (Ioi_subset_Ioi hxc.le)).trans hx.2
  · by_cases hx : 0 ≤ c-d n
    · apply le_of_not_gt; intro hh
      have hs : c-d n ∈ s := ⟨hx,hh.le⟩
      have hle : c ≤ c-d n := csInf_le hb hs
      linarith [hdp n]
    · have hμ : μ (Ioi (c-d n))ᶜ = 0 := by
        rw [compl_Ioi]; exact measure_mono_null (Iic_subset_Iio.mpr (lt_of_not_ge hx)) hv
      have he := measureReal_add_measureReal_compl (μ:=μ) (measurableSet_Ioi (a:=c-d n))
      rw [show μ.real (Ioi (c-d n))ᶜ = 0 by change (μ (Ioi (c-d n))ᶜ).toReal = 0; rw [hμ]; rfl,add_zero,probReal_univ] at he; rwa [he]

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hv : IsValueLaw μ) (p : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) : ∃ w : ℝ → ℝ, Measurable w ∧ (∀ t, 0 ≤ w t ∧ w t ≤ 1) ∧
    (∫ t, w t ∂μ) = p ∧ ∀ r : ℝ, (∫ t in Ici r, w t ∂μ) = min p (μ.real (Ici r)) := by
  obtain he|h := hp.eq_or_lt
  · subst p; exact ⟨fun _ => 0,measurable_const,by simp,by simp,by simp [min_eq_left measureReal_nonneg]⟩
  obtain ⟨c,hc,hlo,hhi'⟩ := cutoff μ hv p h
  have hhi := hhi' hp'
  let u := μ.real (Ioi c)
  let v := μ.real (Ici c)
  let a := (p-u)/(v-u)
  have h₀ : 0 ≤ a := div_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr (hlo.trans hhi))
  have ha : a ≤ 1 := by
    by_cases hu : u=v
    · simp [a,hu]
    · rw [show a = _ from rfl,div_le_one (sub_pos.mpr (lt_of_le_of_ne (hlo.trans hhi) hu))]; linarith only [hhi]
  let w := fun t => (Ioi c).indicator (fun _ => 1-a) t + (Ici c).indicator (fun _ => a) t
  have hm : Measurable w := (measurable_const.indicator measurableSet_Ioi).add (measurable_const.indicator measurableSet_Ici)
  have hb t : 0 ≤ w t ∧ w t ≤ 1 := by
    by_cases ht : c < t
    · simp [w,ht,ht.le]
    · by_cases he : c ≤ t <;> simp [w,ht,he,h₀,ha]
  have hi : Integrable w μ := Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall (fun t => by rw [Real.norm_eq_abs,abs_of_nonneg (hb t).1]; exact (hb t).2))
  have hw : ∫ t, w t ∂μ = p := by
    rw [show w = _ from rfl,integral_add ((integrable_const _).indicator measurableSet_Ioi) ((integrable_const _).indicator measurableSet_Ici),
      integral_indicator_const _ measurableSet_Ioi,integral_indicator_const _ measurableSet_Ici]
    change u*(1-a)+v*a=p
    by_cases hh : v=u
    · rw [hh]; change u ≤ p at hlo; change p ≤ v at hhi; linarith
    · dsimp [a]; field_simp [sub_ne_zero.mpr hh]; ring
  refine ⟨w,hm,hb,hw,fun r => ?_⟩
  by_cases hrc : r ≤ c
  · rw [min_eq_left (hhi.trans (measureReal_mono (Ici_subset_Ici.mpr hrc))),← hw,← integral_indicator measurableSet_Ici]
    apply integral_congr_ae; apply Filter.Eventually.of_forall; intro t
    by_cases hrt : r ≤ t
    · exact indicator_of_mem (show t ∈ Ici r from hrt) _
    · have hct : ¬ c ≤ t := fun h => hrt (hrc.trans h)
      simp [w,Set.indicator,hrt,hct,show ¬c<t from fun h => hct h.le]
  · have hcr := lt_of_not_ge hrc
    rw [min_eq_right ((measureReal_mono (Ici_subset_Ioi.mpr hcr)).trans hlo)]
    calc
      _ = ∫ (_ : ℝ) in Ici r, (1:ℝ) ∂μ := setIntegral_congr_fun measurableSet_Ici (fun t ht => by have hct := hcr.trans_le ht; simp [w,hct,hct.le])
      _ = _ := by simp [smul_eq_mul]
