-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.sec6_1_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:44:32.49017+00:00
-- url     : https://prove2.me/submissions/728353ba-260d-4dae-a339-e4df754db021

import Definitions.hex_38.hex_fa.Def_IdentityTesting39_ExactRadius_MomentPrograms

open MeasureTheory

namespace CMPWork
open IdentityTesting39.ExactRadius

lemma twoPt_integral (a x y : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (f : ℝ → ℝ) :
    ∫ u, f u ∂(ENNReal.ofReal a • Measure.dirac x + ENNReal.ofReal (1-a) • Measure.dirac y)
      = a * f x + (1-a) * f y := by
  have h1 : Integrable f (ENNReal.ofReal a • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal (1-a) • Measure.dirac y) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal ha0,
    ENNReal.toReal_ofReal (by linarith)]
  simp [smul_eq_mul]

lemma twoPoint (q a x y : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    ScalarMoments q (a*x + (1-a)*y) (a*(x-q)^2 + (1-a)*(y-q)^2)
      (a*max (x-q) 0 + (1-a)*max (y-q) 0) (a*max (q-x) 0 + (1-a)*max (q-y) 0) := by
  obtain ⟨ha0, ha1⟩ := ha
  refine ⟨ENNReal.ofReal a • Measure.dirac x + ENNReal.ofReal (1-a) • Measure.dirac y, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · constructor
    simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add ha0 (by linarith)]
    simp
  · rw [ae_iff]
    have hm : MeasurableSet {u : ℝ | ¬ u ∈ Set.Icc (0:ℝ) 1} := measurableSet_Icc.compl
    simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hm, smul_eq_mul]
    simp only [Set.indicator, Set.mem_ofPred_eq, hx, hy, not_true_eq_false, if_false, mul_zero,
      add_zero]
  all_goals rw [twoPt_integral a x y ha0 ha1]


lemma quad_cs (π W e : ℝ) (h : ∀ t : ℝ, 0 ≤ W - 2*t*e + t^2*π) : e^2 ≤ π*W := by
  have := discrim_le_zero (K := ℝ) (a := π) (b := -2*e) (c := W) (fun t => by
    have := h t; nlinarith)
  unfold discrim at this; nlinarith

lemma momentFacts (q r w e d : ℝ) (hq : 0 ≤ q) (h : ScalarMoments q r w e d) :
    ∃ π Wp Wm : ℝ, 0 ≤ π ∧ π ≤ 1 ∧ 0 ≤ Wp ∧ 0 ≤ Wm ∧ w = Wp + Wm ∧
      e^2 ≤ π*Wp ∧ d^2 ≤ (1-π)*Wm ∧ d ≤ q*(1-π) ∧ e ≤ (1-q)*π ∧
      r = q - d + e ∧ 0 ≤ d ∧ 0 ≤ e := by
  obtain ⟨μ, hμ, hsupp, hr, hw, he, hd⟩ := h
  set S : Set ℝ := {u | q < u} with hS
  have hSm : MeasurableSet S := measurableSet_lt measurable_const measurable_id
  have hbd : ∀ f : ℝ → ℝ, Continuous f → Integrable f μ := by
    intro f hf
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
      hf.continuousOn
    exact Integrable.of_bound hf.aestronglyMeasurable C
      (hsupp.mono fun u hu => hC u hu)
  have hind : Integrable (S.indicator (1 : ℝ → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator hSm
  have cP : Continuous fun u : ℝ => max (u-q) 0 := by fun_prop
  have cM : Continuous fun u : ℝ => max (q-u) 0 := by fun_prop
  have iP := hbd _ cP
  have iM := hbd _ cM
  have iP2 := hbd (fun u => (max (u-q) 0)^2) (by fun_prop)
  have iM2 := hbd (fun u => (max (q-u) 0)^2) (by fun_prop)
  set π := μ.real S
  have hπ : ∫ u, S.indicator 1 u ∂μ = π := integral_indicator_one hSm
  have hπ1 : π ≤ 1 := by
    simp only [π, Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  refine ⟨π, ∫ u, (max (u-q) 0)^2 ∂μ, ∫ u, (max (q-u) 0)^2 ∂μ, measureReal_nonneg, hπ1,
    integral_nonneg fun _ => sq_nonneg _, integral_nonneg fun _ => sq_nonneg _, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [hw, ← integral_add iP2 iM2]
    congr 1; funext u
    rcases le_total u q with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · apply quad_cs
    intro t
    have hint : ∫ u, ((max (u-q) 0)^2 - 2*t*max (u-q) 0 + t^2 * S.indicator 1 u) ∂μ
        = (∫ u, (max (u-q) 0)^2 ∂μ) - 2*t*e + t^2*π := by
      have i1 : Integrable (fun u => max (u-q) 0 ^ 2 - 2*t*max (u-q) 0) μ :=
        iP2.sub (iP.const_mul _)
      rw [integral_add i1 (hind.const_mul _), integral_sub iP2
        (iP.const_mul _), integral_const_mul, integral_const_mul, hπ, he]
    rw [← hint]
    apply integral_nonneg
    intro u
    show (0:ℝ) ≤ _
    by_cases hu : q < u
    · simp only [Set.indicator, S, Set.mem_ofPred_eq, hu, if_true, Pi.one_apply,
        max_eq_left (le_of_lt (sub_pos.mpr hu))]
      nlinarith [sq_nonneg (u-q-t)]
    · simp only [Set.indicator, S, Set.mem_ofPred_eq, hu, if_false,
        max_eq_right (sub_nonpos.mpr (le_of_not_gt hu))]
      simp
  · apply quad_cs
    intro t
    have hint : ∫ u, ((max (q-u) 0)^2 - 2*t*max (q-u) 0 + (t^2 - t^2 * S.indicator 1 u)) ∂μ
        = (∫ u, (max (q-u) 0)^2 ∂μ) - 2*t*d + t^2*(1-π) := by
      have i1 : Integrable (fun u => max (q-u) 0 ^ 2 - 2*t*max (q-u) 0) μ :=
        iM2.sub (iM.const_mul _)
      have i2 : Integrable (fun u => t^2 - t^2 * S.indicator 1 u) μ :=
        (integrable_const _).sub (hind.const_mul _)
      rw [integral_add i1 i2,
        integral_sub iM2 (iM.const_mul _), integral_sub (integrable_const _) (hind.const_mul _),
        integral_const_mul, integral_const_mul, hπ, ← hd, integral_const]
      simp; ring
    rw [← hint]
    apply integral_nonneg
    intro u
    show (0:ℝ) ≤ _
    by_cases hu : q < u
    · simp only [Set.indicator, S, Set.mem_ofPred_eq, hu, if_true, Pi.one_apply,
        max_eq_right (sub_nonpos.mpr (le_of_lt hu))]
      simp
    · simp only [Set.indicator, S, Set.mem_ofPred_eq, hu, if_false,
        max_eq_left (sub_nonneg.mpr (le_of_not_gt hu))]
      nlinarith [sq_nonneg (q-u-t)]
  · -- d ≤ q(1-π)
    have : ∫ u, max (q-u) 0 ∂μ ≤ ∫ u, (q - q * S.indicator 1 u) ∂μ := by
      apply integral_mono_ae iM ((integrable_const _).sub (hind.const_mul _))
      filter_upwards [hsupp] with u hu
      show max (q-u) 0 ≤ q - q * S.indicator 1 u
      by_cases hq' : q < u
      · have h1 : S.indicator (1 : ℝ → ℝ) u = 1 := by simp [Set.indicator, S, hq']
        rw [h1, max_eq_right (sub_nonpos.mpr (le_of_lt hq'))]; simp
      · have h1 : S.indicator (1 : ℝ → ℝ) u = 0 := by simp [Set.indicator, S, hq']
        rw [h1]; simp only [mul_zero, sub_zero, max_le_iff]; exact ⟨by linarith [hu.1], hq⟩
    rw [integral_sub (integrable_const _) (hind.const_mul _), integral_const_mul, hπ,
      integral_const] at this
    simp at this; rw [hd]; linarith
  · -- e ≤ (1-q)π
    have : ∫ u, max (u-q) 0 ∂μ ≤ ∫ u, (1-q) * S.indicator 1 u ∂μ := by
      apply integral_mono_ae iP (hind.const_mul _)
      filter_upwards [hsupp] with u hu
      by_cases hq' : q < u
      · have h1 : S.indicator (1 : ℝ → ℝ) u = 1 := by simp [Set.indicator, S, hq']
        rw [h1, max_eq_left (le_of_lt (sub_pos.mpr hq')), mul_one]; linarith [hu.2]
      · have h1 : S.indicator (1 : ℝ → ℝ) u = 0 := by simp [Set.indicator, S, hq']
        rw [h1, max_eq_right (sub_nonpos.mpr (le_of_not_gt hq'))]; simp
    rw [integral_const_mul, hπ] at this; rw [he]; linarith
  · have hid : ∫ u, u ∂μ = ∫ u, (q + max (u-q) 0 - max (q-u) 0) ∂μ := by
      congr 1; funext u
      rcases le_total u q with h | h
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    have i1 : Integrable (fun u => q + max (u-q) 0) μ := (integrable_const _).add iP
    rw [hr, hid, integral_sub i1 iM, integral_add (integrable_const _) iP,
      integral_const, ← he, ← hd]
    simp; ring
  · rw [hd]; exact integral_nonneg fun _ => le_max_right _ _
  · rw [he]; exact integral_nonneg fun _ => le_max_right _ _


lemma mono_aux (D E a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hbd : b*D ≤ E*(1-b)) : D^2/(1-b) + E^2/b ≤ D^2/(1-a) + E^2/a := by
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  have h1b : 0 < 1 - b := by linarith
  have h1a : 0 < 1 - a := by linarith
  have had : a*D ≤ E*(1-a) := by nlinarith
  have hk : D^2*(a*b) ≤ E^2*((1-a)*(1-b)) := by
    have := mul_le_mul had hbd (by positivity) (by positivity)
    nlinarith
  rw [div_add_div _ _ h1b.ne' hb0.ne', div_add_div _ _ h1a.ne' ha.ne',
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hk)]

lemma refl_ineq1 (q d e : ℝ) (he : 0 ≤ e) (hed : e ≤ d) (hdq : d < q) :
    d^2*q/(q-e) + e*q ≤ d*q + e^2*q/(q-d) := by
  have hqe : 0 < q - e := by linarith
  have hqd : 0 < q - d := by linarith
  have hq : 0 < q := by linarith
  have key : d^2/(q-e) + e ≤ d + e^2/(q-d) := by
    rw [div_add' _ _ _ hqe.ne', add_div' _ _ _ hqd.ne', div_le_div_iff₀ hqe hqd]
    nlinarith [mul_nonneg (sub_nonneg.mpr hed) (sq_nonneg (q-d-e))]
  have : d^2*q/(q-e) + e*q = (d^2/(q-e) + e)*q := by ring
  have h2 : d*q + e^2*q/(q-d) = (d + e^2/(q-d))*q := by ring
  rw [this, h2]; exact mul_le_mul_of_nonneg_right key hq.le

lemma refl_ineq2 (q d e : ℝ) (hde : d ≤ e) (hd : 0 ≤ d) (hdq : d < q) :
    d^2*q/(q-d) + d*q ≤ d*q + e^2*q/(q-d) := by
  have hqd : 0 < q - d := by linarith
  have : d^2*q/(q-d) ≤ e^2*q/(q-d) := by
    apply div_le_div_of_nonneg_right _ hqd.le
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    nlinarith
  linarith

lemma div_le_of_sq (d π W : ℝ) (hπ : 0 ≤ π) (hW : 0 ≤ W) (h : d^2 ≤ π*W) : d^2/π ≤ W := by
  rcases eq_or_lt_of_le hπ with h0 | h0
  · rw [← h0, div_zero]; exact hW
  · rw [div_le_iff₀ h0]; linarith

lemma mul_div_cancel_aux (d π : ℝ) (hπ : 0 ≤ π) (h : 0 ≤ d) (h' : π = 0 → d = 0) :
    π * (d/π) = d := by
  rcases eq_or_lt_of_le hπ with h0 | h0
  · rw [← h0, h' h0.symm]; simp
  · field_simp

set_option maxHeartbeats 4000000 in
/-- The reflected/projected scalar law: excess `d`, deficit `min e d`, smaller raw moment. -/
lemma reflectCoord (q r w e d : ℝ) (hq : 0 < q) (hq2 : q ≤ 1/2) (h : ScalarMoments q r w e d) :
    ∃ w', 0 ≤ w' ∧ w' ≤ w ∧ ScalarMoments q (q + d - min e d) w' d (min e d) := by
  obtain ⟨π, Wp, Wm, hπ0, hπ1, hWp, hWm, hw, hep, hdm, hdq, heq, hr, hd0, he0⟩ :=
    momentFacts q r w e d hq.le h
  set e₁ := min e d with he₁
  have he₁0 : 0 ≤ e₁ := le_min he0 hd0
  have he₁e : e₁ ≤ e := min_le_left _ _
  have he₁d : e₁ ≤ d := min_le_right _ _
  have hdW : d^2/(1-π) ≤ Wm := div_le_of_sq d (1-π) Wm (by linarith) hWm hdm
  have heW : e^2/π ≤ Wp := div_le_of_sq e π Wp hπ0 hWp hep
  have he₁W : e₁^2/π ≤ Wp := le_trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ he₁0 he₁e 2) hπ0) heW
  by_cases hc : e₁ ≤ q*π
  · -- case I
    set u1 := d/(1-π) with hu1
    set u2 := e₁/π with hu2
    have hA : (1-π)*u1 = d := mul_div_cancel_aux d (1-π) (by linarith) hd0
      (fun h0 => le_antisymm (by nlinarith) hd0)
    have hB : π*u2 = e₁ := mul_div_cancel_aux e₁ π hπ0 he₁0
      (fun h0 => le_antisymm (by rw [h0] at hc; linarith) he₁0)
    have hu10 : 0 ≤ u1 := div_nonneg hd0 (by linarith)
    have hu20 : 0 ≤ u2 := div_nonneg he₁0 hπ0
    have hu1q : u1 ≤ q := by
      rcases eq_or_lt_of_le (show 0 ≤ 1-π by linarith) with h0 | h0
      · rw [hu1, ← h0, div_zero]; exact hq.le
      · rw [hu1, div_le_iff₀ h0]; linarith
    have hu2q : u2 ≤ q := by
      rcases eq_or_lt_of_le hπ0 with h0 | h0
      · rw [hu2, ← h0, div_zero]; exact hq.le
      · rw [hu2, div_le_iff₀ h0]; linarith
    have hT := twoPoint q (1-π) (q+u1) (q-u2) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    refine ⟨(1-π)*((q+u1)-q)^2 + (1-(1-π))*((q-u2)-q)^2,
      add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (mul_nonneg (by linarith) (sq_nonneg _)),
      ?_, ?_⟩
    · have e1 : (1-π)*((q+u1)-q)^2 = d^2/(1-π) := by
        rw [hu1]
        rcases eq_or_lt_of_le (show 0 ≤ 1-π by linarith) with h0 | h0
        · rw [← h0]; simp
        · field_simp; ring
      have e2 : (1-(1-π))*((q-u2)-q)^2 = e₁^2/π := by
        rw [hu2]
        rcases eq_or_lt_of_le hπ0 with h0 | h0
        · rw [← h0]; simp
        · field_simp; ring
      rw [e1, e2]; linarith
    · convert hT using 1
      · linear_combination (-1:ℝ)*hA + hB
      · have : max (q+u1-q) 0 = u1 := by rw [show q+u1-q = u1 by ring]; exact max_eq_left hu10
        have h2 : max (q-u2-q) 0 = 0 := by rw [show q-u2-q = -u2 by ring]; simp [hu20]
        rw [this, h2]; linarith
      · have : max (q-(q+u1)) 0 = 0 := by rw [show q-(q+u1) = -u1 by ring]; simp [hu10]
        have h2 : max (q-(q-u2)) 0 = u2 := by rw [show q-(q-u2) = u2 by ring]; exact max_eq_left hu20
        rw [this, h2]; linarith
  · -- case II
    push Not at hc
    have hπpos : 0 < π := by
      rcases eq_or_lt_of_le hπ0 with h0 | h0
      · exfalso
        rw [← h0] at hep
        have : e = 0 := by nlinarith
        rw [← h0] at hc; linarith
      · exact h0
    have hdq' : d < q := by nlinarith
    have he₁pos : 0 < e₁ := by nlinarith
    obtain ⟨p, hp⟩ : ∃ p : ℝ, p = e₁/q := ⟨_, rfl⟩
    have hpq : p*q = e₁ := by rw [hp, div_mul_cancel₀ _ hq.ne']
    have hp1 : p < 1 := by rw [hp, div_lt_one hq]; linarith
    have hpπ : π < p := by rw [hp, lt_div_iff₀ hq]; linarith
    have hp0 : 0 < p := by linarith
    have h1p : 0 < 1 - p := by linarith
    obtain ⟨u1, hu1⟩ : ∃ u1 : ℝ, u1 = d/(1-p) := ⟨_, rfl⟩
    have hA : (1-p)*u1 = d := by rw [hu1, mul_div_cancel₀ _ h1p.ne']
    have hu10 : 0 ≤ u1 := by rw [hu1]; exact div_nonneg hd0 h1p.le
    have hfeas : d*q + (1-q)*e₁ ≤ q*(1-q) := by
      have h1 : d*(1-q) + e*q ≤ q*(1-q) := by nlinarith
      rcases le_total e d with hed | hed
      · have : e₁ = e := min_eq_left hed
        rw [this]; nlinarith
      · have : e₁ = d := min_eq_right hed
        rw [this]; nlinarith
    have hu1q : u1 ≤ 1 - q := by
      have : (1-p)*q = q - e₁ := by linear_combination -hpq
      by_contra hcon
      push Not at hcon
      have : (1-p)*(1-q) < d := by rw [← hA]; exact mul_lt_mul_of_pos_left hcon h1p
      nlinarith
    have hT := twoPoint q (1-p) (q+u1) 0 ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨le_refl _, zero_le_one⟩
    refine ⟨(1-p)*((q+u1)-q)^2 + (1-(1-p))*(0-q)^2,
      add_nonneg (mul_nonneg h1p.le (sq_nonneg _)) (mul_nonneg (by linarith) (sq_nonneg _)),
      ?_, ?_⟩
    · have hw' : (1-p)*((q+u1)-q)^2 + (1-(1-p))*(0-q)^2 = d^2/(1-p) + e₁*q := by
        rw [← hA, ← hpq]; field_simp; ring
      rw [hw']
      have h10 : d^2/(1-p) = d^2*q/(q-e₁) := by
        rw [← hpq, show q - p*q = q*(1-p) by ring]; field_simp
      have hgoal : d^2/(1-p) + e₁*q ≤ d^2/(1-π) + e^2/π := by
        by_cases hsub : d + e₁ ≤ q
        · have hm := mono_aux d e₁ π p hπpos hpπ.le hp1 hd0 he₁0 (by
            have h1 : p*d ≤ p*(q-e₁) := mul_le_mul_of_nonneg_left (by linarith) hp0.le
            have h2 : p*(q-e₁) = e₁*(1-p) := by linear_combination hpq
            linarith)
          have h3 : e₁^2/p = e₁*q := by rw [← hpq]; field_simp
          have h4 : e₁^2/π ≤ e^2/π := div_le_div_of_nonneg_right
            (pow_le_pow_left₀ he₁0 he₁e 2) hπ0
          linarith
        · push Not at hsub
          have hdpos : 0 < d := by linarith
          obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 - d/q := ⟨_, rfl⟩
          have hdq1 : d/q ≤ 1-π := by rw [div_le_iff₀ hq]; linarith
          have hdq0 : 0 < d/q := div_pos hdpos hq
          have hsd : s*q = q - d := by rw [hs, sub_mul, div_mul_cancel₀ _ hq.ne']; ring
          have hπs : π ≤ s := by rw [hs]; linarith
          have hs1 : s < 1 := by rw [hs]; linarith
          have h7 : (q-d)*d ≤ e*d := by
            apply mul_le_mul_of_nonneg_right _ hd0
            have : e₁ ≤ e := he₁e
            linarith
          have h5 : s*d*q = (q-d)*d := by rw [mul_right_comm, hsd]
          have h6 : e*(1-s)*q = e*d := by
            have : (1-s)*q = d := by linear_combination -hsd
            rw [mul_assoc, this]
          have hsde : s*d ≤ e*(1-s) := by
            by_contra hcon
            push Not at hcon
            have := mul_lt_mul_of_pos_right hcon hq
            linarith only [this, h5, h6, h7]
          have hm := mono_aux d e π s hπpos hπs hs1 hd0 he0 hsde
          have hs0 : 0 < s := by linarith only [hπs, hπpos]
          have h8 : d^2/(1-s) = d*q := by
            have : 1 - s = d/q := by rw [hs]; ring
            rw [this]; field_simp
          have h9 : e^2/s = e^2*q/(q-d) := by
            rw [← hsd]; field_simp
          have h11 : d^2*q/(q-e₁) + e₁*q ≤ d*q + e^2*q/(q-d) := by
            rcases le_total e d with hed | hed
            · have : e₁ = e := min_eq_left hed
              rw [this]; exact refl_ineq1 q d e he0 hed hdq'
            · have : e₁ = d := min_eq_right hed
              rw [this]; exact refl_ineq2 q d e hed hd0 hdq'
          linarith
      linarith
    · convert hT using 1
      · linear_combination (-1:ℝ)*hA + hpq
      · have : max (q+u1-q) 0 = u1 := by rw [show q+u1-q = u1 by ring]; exact max_eq_left hu10
        have h2 : max (0-q) 0 = 0 := by rw [show (0:ℝ)-q = -q by ring]; simp [hq.le]
        rw [this, h2]; linarith
      · have : max (q-(q+u1)) 0 = 0 := by rw [show q-(q+u1) = -u1 by ring]; simp [hu10]
        have h2 : max (q-0) 0 = q := by rw [sub_zero]; exact max_eq_left hq.le
        rw [this, h2]; linarith


lemma tri_nonneg (q r : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r) : 0 ≤ triangularCost q r :=
  div_nonneg (sq_nonneg _) (by linarith)

lemma col_nonneg (q w : ℝ) (hw : 0 ≤ w) : 0 ≤ collisionCost q w :=
  div_nonneg (sq_nonneg _) (by positivity)

lemma col_mono (q w' w : ℝ) (hq : 0 < q) (h0 : 0 ≤ w') (h1 : w' ≤ w) :
    collisionCost q w' ≤ collisionCost q w := by
  unfold collisionCost
  rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
  have : w'^2 ≤ w^2 := pow_le_pow_left₀ h0 h1 2
  nlinarith [mul_nonneg (mul_nonneg h0 (by linarith : (0:ℝ) ≤ w)) (sub_nonneg.mpr h1)]

lemma tri_reflect (q r : ℝ) (hq : 0 < q) (hr : 0 ≤ r) :
    triangularCost q (q + max (q - r) 0) ≤ triangularCost q r := by
  unfold triangularCost
  rcases le_total r q with h | h
  · rw [max_eq_left (by linarith)]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have : (q + (q - r) - q)^2 = (r-q)^2 := by ring
    rw [this]; nlinarith [sq_nonneg (r-q)]
  · rw [max_eq_right (by linarith)]; simp only [add_zero, sub_self]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    exact div_nonneg (sq_nonneg _) (by linarith)

lemma amgm_coord (q r t : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r) (ht : 0 < t) :
    max (q - r) 0 ≤ triangularCost q r / (2*t) + t*q := by
  have hT := tri_nonneg q r hq hr
  rcases le_or_gt (q - r) 0 with h | h
  · rw [max_eq_right h]; positivity
  · rw [max_eq_left h.le]
    have hrq : 0 < r + q := by linarith
    have hsq : (q - r)^2 ≤ 2*q*triangularCost q r := by
      unfold triangularCost
      have : (r-q)^2/(r+q)*(r+q) = (q-r)^2 := by field_simp; ring
      nlinarith [div_nonneg (sq_nonneg (r-q)) hrq.le]
    have hA : 0 ≤ triangularCost q r / (2*t) + t*q := by positivity
    have key : (q-r)^2 ≤ (triangularCost q r / (2*t) + t*q)^2 := by
      have : (triangularCost q r / (2*t) + t*q)^2 =
          (triangularCost q r / (2*t) - t*q)^2 + 2*q*triangularCost q r := by
        field_simp; ring
      nlinarith [sq_nonneg (triangularCost q r / (2*t) - t*q)]
    exact (abs_le_of_sq_le_sq' key hA).2

/-- per-coordinate tail data -/
lemma tailCoord (q r w e d : ℝ) (hq0 : 0 ≤ q) (hq2 : q ≤ 1/2) (h : ScalarMoments q r w e d) :
    ∃ t : Fin 4 → ℝ, ScalarMoments q (t 0) (t 1) (t 2) (t 3) ∧ t 2 = d ∧
      t 0 = q + max (q - r) 0 ∧ triangularCost q (t 0) ≤ triangularCost q r ∧
      collisionCost q (t 1) ≤ collisionCost q w ∧ 0 ≤ r := by
  obtain ⟨π, Wp, Wm, hπ0, hπ1, hWp, hWm, hw, hep, hdm, hdq, heq, hr, hd0, he0⟩ :=
    momentFacts q r w e d hq0 h
  rcases eq_or_lt_of_le hq0 with hq | hq
  · subst hq
    have hd : d = 0 := le_antisymm (by linarith) hd0
    have hr0 : 0 ≤ r := by linarith
    refine ⟨![0,0,0,0], ?_, ?_, ?_, ?_, ?_, hr0⟩
    · have := twoPoint 0 1 0 0 ⟨zero_le_one, le_refl _⟩ ⟨le_refl _, zero_le_one⟩
        ⟨le_refl _, zero_le_one⟩
      convert this using 1 <;> simp
    · simp [hd]
    · simp only [Matrix.cons_val_zero]; rw [max_eq_right (by linarith)]; ring
    · simp only [Matrix.cons_val_zero]; unfold triangularCost; simp
      exact div_nonneg (sq_nonneg _) hr0
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      unfold collisionCost; simp
      exact div_nonneg (sq_nonneg _) (by linarith)
  · obtain ⟨w', hw'0, hw'w, hsm⟩ := reflectCoord q r w e d hq hq2 h
    have hr0 : 0 ≤ r := by nlinarith [mul_nonneg hq.le hπ0]
    have hmax : max (q - r) 0 = d - min e d := by
      rcases le_total e d with hed | hed
      · rw [min_eq_left hed, max_eq_left (by linarith)]; linarith
      · rw [min_eq_right hed, max_eq_right (by linarith)]; ring
    refine ⟨![q + d - min e d, w', d, min e d], ?_, ?_, ?_, ?_, ?_, hr0⟩
    · simpa using hsm
    · simp
    · simp; linarith
    · simp only [Matrix.cons_val_zero]
      have : q + d - min e d = q + max (q - r) 0 := by rw [hmax]; ring
      rw [this]; exact tri_reflect q r hq hr0
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      exact col_mono q w' w hq hw'0 hw'w


lemma delta_bound (Δ M : ℝ) (hΔ : 0 ≤ Δ) (hM : 0 ≤ M) (h : ∀ t : ℝ, 0 < t → Δ ≤ M/(2*t) + t) :
    Δ^2 ≤ 2*M := by
  rcases eq_or_lt_of_le hΔ with h0 | h0
  · rw [← h0]; nlinarith
  · have := h (Δ/2) (by linarith)
    have h2 : M/(2*(Δ/2)) = M/Δ := by ring_nf
    rw [h2] at this
    have h3 : Δ/2 ≤ M/Δ := by linarith
    rw [le_div_iff₀ h0] at h3; nlinarith

set_option maxHeartbeats 4000000 in
theorem core {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε n : ℝ) (i₀ : ι)
    (hq : ProbabilityVector q) (hL : Largest q i₀) (h8 : 1/8 ≤ q i₀) (hn : 1 ≤ n)
    (x : MomentFamily ι) (hx : x ∈ feasibleMoments q ε (.deficit i₀))
    (hobj : objective q (.deficit i₀) n x ≤ 1/1000) :
    ∃ y ∈ feasibleMoments q ε (.excess i₀),
      objective q (.excess i₀) n y ≤ 13 * objective q (.deficit i₀) n x := by
  classical
  obtain ⟨hsm, hnn, hsum, hzero, hrad⟩ := hx
  have hq0 : ∀ i, 0 ≤ q i := hq.1
  have hqsum : ∑ i, q i = 1 := hq.2
  set tail := Finset.univ.erase i₀ with htail
  have hsplit : ∀ f : ι → ℝ, ∑ i, f i = f i₀ + ∑ i ∈ tail, f i := fun f =>
    (Finset.add_sum_erase _ f (Finset.mem_univ i₀)).symm
  have htailq : ∑ i ∈ tail, q i = 1 - q i₀ := by rw [hsplit q] at hqsum; linarith
  have hq2 : ∀ i ∈ tail, q i ≤ 1/2 := by
    intro i hi
    have h1 : q i ≤ ∑ j ∈ tail, q j := Finset.single_le_sum (fun j _ => hq0 j) hi
    have h2 := hL i
    linarith
  have hex : ∀ i, ∃ t : Fin 4 → ℝ, i ∈ tail →
      (ScalarMoments (q i) (t 0) (t 1) (t 2) (t 3) ∧ t 2 = x i 3 ∧
      t 0 = q i + max (q i - x i 0) 0 ∧ triangularCost (q i) (t 0) ≤ triangularCost (q i) (x i 0) ∧
      collisionCost (q i) (t 1) ≤ collisionCost (q i) (x i 1)) := by
    intro i
    by_cases hi : i ∈ tail
    · obtain ⟨t, h1, h2, h3, h4, h5, -⟩ := tailCoord (q i) (x i 0) (x i 1) (x i 2) (x i 3) (hq0 i)
        (hq2 i hi) (hsm i hi)
      exact ⟨t, fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose T hT using hex
  set y : MomentFamily ι := fun i => if i = i₀ then ![1 - ∑ j ∈ tail, T j 0, 0, 0, 0] else T i
    with hy
  have hyt : ∀ i ∈ tail, y i = T i := by
    intro i hi; simp [hy, (Finset.mem_erase.mp hi).1]
  have hyh : y i₀ = ![1 - ∑ j ∈ tail, T j 0, 0, 0, 0] := by simp [hy]
  set Δ := ∑ i ∈ tail, max (q i - x i 0) 0 with hΔ
  have hΔ0 : 0 ≤ Δ := Finset.sum_nonneg fun i _ => le_max_right _ _
  have hy0 : y i₀ 0 = q i₀ - Δ := by
    rw [hyh]; simp only [Matrix.cons_val_zero]
    have : ∑ j ∈ tail, T j 0 = ∑ j ∈ tail, (q j + max (q j - x j 0) 0) :=
      Finset.sum_congr rfl fun j hj => (hT j hj).2.2.1
    rw [this, Finset.sum_add_distrib, htailq]; ring
  -- mean cost of x
  set M := meanCost q x with hMdef
  have hTx : ∀ i, 0 ≤ triangularCost (q i) (x i 0) := fun i => tri_nonneg _ _ (hq0 i) (hnn i)
  have hMtail : ∑ i ∈ tail, triangularCost (q i) (x i 0) ≤ M := by
    rw [hMdef, meanCost, hsplit]; linarith [hTx i₀]
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => hTx i
  have hMsmall : M ≤ 1/1000 := by
    have : n * M ≤ objective q (.deficit i₀) n x := le_max_left _ _
    nlinarith
  -- Δ bound
  have hΔt : ∀ t : ℝ, 0 < t → Δ ≤ M/(2*t) + t := by
    intro t ht
    have h1 : Δ ≤ ∑ i ∈ tail, (triangularCost (q i) (x i 0)/(2*t) + t*q i) :=
      Finset.sum_le_sum fun i _ => amgm_coord (q i) (x i 0) t (hq0 i) (hnn i) ht
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, htailq] at h1
    have h2 : (∑ i ∈ tail, triangularCost (q i) (x i 0))/(2*t) ≤ M/(2*t) :=
      div_le_div_of_nonneg_right hMtail (by linarith)
    have h3 : t*(1 - q i₀) ≤ t := by nlinarith [hq0 i₀]
    linarith
  have hΔ2 : Δ^2 ≤ 2*M := delta_bound Δ M hΔ0 hM0 hΔt
  have hΔs : Δ ≤ 1/16 := by nlinarith
  -- head cost
  have hhead : triangularCost (q i₀) (y i₀ 0) ≤ 11*M := by
    rw [hy0]; unfold triangularCost
    have : (q i₀ - Δ - q i₀)^2 = Δ^2 := by ring
    rw [this, div_le_iff₀ (by linarith)]
    nlinarith
  -- costs of y
  have hmean : meanCost q y ≤ 12*M := by
    rw [meanCost, hsplit]
    have : ∑ i ∈ tail, triangularCost (q i) (y i 0) ≤ ∑ i ∈ tail, triangularCost (q i) (x i 0) :=
      Finset.sum_le_sum fun i hi => by rw [hyt i hi]; exact (hT i hi).2.2.2.1
    linarith
  have hquad : quadraticCost q (.excess i₀) y ≤ quadraticCost q (.deficit i₀) x := by
    unfold quadraticCost quadraticCoords
    exact Finset.sum_le_sum fun i hi => by rw [hyt i hi]; exact (hT i hi).2.2.2.2
  have hquad0 : 0 ≤ quadraticCost q (.excess i₀) y := by
    unfold quadraticCost quadraticCoords
    refine Finset.sum_nonneg fun i hi => ?_
    rw [hyt i hi]
    obtain ⟨μ, hμ, -, -, hw, -⟩ := (hT i hi).1
    exact col_nonneg _ _ (by rw [hw]; exact integral_nonneg fun _ => sq_nonneg _)
  refine ⟨y, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi; rw [hyt i hi]; exact (hT i hi).1
  · intro i
    by_cases hi : i ∈ tail
    · rw [hyt i hi, (hT i hi).2.2.1]; linarith [hq0 i, le_max_right (q i - x i 0) 0]
    · have : i = i₀ := by simpa [htail] using hi
      subst this; rw [hy0]; linarith
  · rw [hsplit, hyh]; simp only [Matrix.cons_val_zero]
    have : ∑ i ∈ tail, y i 0 = ∑ j ∈ tail, T j 0 :=
      Finset.sum_congr rfl fun i hi => by rw [hyt i hi]
    rw [this]; ring
  · intro i hi
    have : i = i₀ := by simpa [quadraticCoords] using hi
    subst this; rw [hyh]; simp
  · show ε ≤ ∑ i ∈ tail, y i 2
    have : ∑ i ∈ tail, y i 2 = ∑ i ∈ tail, x i 3 :=
      Finset.sum_congr rfl fun i hi => by rw [hyt i hi]; exact (hT i hi).2.1
    rw [this]; exact hrad
  · unfold objective
    have hC0 : 0 ≤ quadraticCost q (.deficit i₀) x := le_trans hquad0 hquad
    have hn0 : 0 ≤ n := by linarith
    apply max_le
    · calc n * meanCost q y ≤ n * (12*M) := mul_le_mul_of_nonneg_left hmean hn0
        _ ≤ 13 * (n*M) := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
    · calc n^2 * quadraticCost q (.excess i₀) y ≤ n^2 * quadraticCost q (.deficit i₀) x :=
            mul_le_mul_of_nonneg_left hquad (sq_nonneg _)
        _ ≤ 13 * (n^2 * quadraticCost q (.deficit i₀) x) := by nlinarith [sq_nonneg n]
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

end CMPWork

open IdentityTesting39.ExactRadius in
theorem solution :
    ∃ j₀ K : ℝ, 0 < j₀ ∧ 0 < K ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε n : ℝ) (i₀ : ι),
      ProbabilityVector q → StrictRadius q ε → Largest q i₀ →
      1/8 ≤ q i₀ → q i₀ < 1 → 1 ≤ n*(1-q i₀) →
      (feasibleMoments q ε (.deficit i₀)).Nonempty →
      programValue q ε n (.deficit i₀) ≤ j₀ →
      programValue q ε n (.excess i₀) ≤ K*programValue q ε n (.deficit i₀) := by
  refine ⟨1/2000, 13, by norm_num, by norm_num, ?_⟩
  intro ι _ _ q ε n i₀ hq _ hL h8 h1 hn hne hv
  have hq0 : ∀ i, 0 ≤ q i := hq.1
  have hn1 : 1 ≤ n := by nlinarith [hq0 i₀]
  -- objective is nonnegative on feasible families
  have hobj0 : ∀ (B : Branch ι) (x : MomentFamily ι), x ∈ feasibleMoments q ε B →
      0 ≤ objective q B n x := by
    intro B x hx
    have : 0 ≤ n * meanCost q x := mul_nonneg (by linarith)
      (Finset.sum_nonneg fun i _ => CMPWork.tri_nonneg _ _ (hq0 i) (hx.2.1 i))
    exact le_trans this (le_max_left _ _)
  set S := objective q (.deficit i₀) n '' feasibleMoments q ε (.deficit i₀)
  have hSne : S.Nonempty := hne.image _
  have hv0 : 0 ≤ programValue q ε n (.deficit i₀) := by
    apply le_csInf hSne
    rintro _ ⟨x, hx, rfl⟩; exact hobj0 _ x hx
  have hstep : ∀ δ : ℝ, 0 < δ → δ ≤ 1/2000 →
      programValue q ε n (.excess i₀) ≤ 13 * (programValue q ε n (.deficit i₀) + δ) := by
    intro δ hδ hδ1
    obtain ⟨a, ⟨x, hx, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos hSne hδ
    have hsmall : objective q (.deficit i₀) n x ≤ 1/1000 := by
      have : sInf S = programValue q ε n (.deficit i₀) := rfl
      linarith
    obtain ⟨y, hy, hyb⟩ := CMPWork.core q ε n i₀ hq hL h8 hn1 x hx hsmall
    have : programValue q ε n (.excess i₀) ≤ objective q (.excess i₀) n y := by
      apply csInf_le
      · exact ⟨0, by rintro _ ⟨z, hz, rfl⟩; exact hobj0 _ z hz⟩
      · exact ⟨y, hy, rfl⟩
    have h2 : sInf S = programValue q ε n (.deficit i₀) := rfl
    linarith
  by_contra hcon
  push Not at hcon
  set v := programValue q ε n (.deficit i₀)
  set u := programValue q ε n (.excess i₀)
  have hpos : 0 < (u - 13*v)/26 := by linarith
  have := hstep (min (1/2000) ((u - 13*v)/26)) (lt_min (by norm_num) hpos) (min_le_left _ _)
  have h3 := min_le_right (1/2000 : ℝ) ((u - 13*v)/26)
  linarith
