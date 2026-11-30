-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.head_project
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:04:52.683575+00:00
-- url     : https://prove2.me/submissions/dbdb2a04-a81b-4251-829c-328ae864841b

import Definitions.hex_fc.hex_0f.Def_IdentityTesting39_ExactRadius_HeadLaws

open MeasureTheory

namespace HPWork
open IdentityTesting39.ExactRadius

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

lemma key_cs (π a b : ℝ) (h0 : 0 < π) (h1 : π < 1) :
    (a+b)^2 ≤ b^2/π + a^2/(1-π) := by
  have h1' : 0 < 1 - π := by linarith
  rw [div_add_div _ _ h0.ne' h1'.ne', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (b*(1-π) - a*π)]

lemma col_mono' (q w' w : ℝ) (h0 : 0 ≤ w') (h1 : w' ≤ w) :
    collisionCost q w' ≤ collisionCost q w := by
  unfold collisionCost
  rcases eq_or_lt_of_le h0 with h | h
  · rw [← h]; simp; exact div_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg q])
  rw [div_le_div_iff₀ (by positivity) (by nlinarith [sq_nonneg q])]
  have : w'^2 ≤ w^2 := pow_le_pow_left₀ h0 h1 2
  nlinarith [mul_nonneg (mul_nonneg h0 (by linarith : (0:ℝ) ≤ w)) (sub_nonneg.mpr h1),
    mul_nonneg (sq_nonneg q) (sub_nonneg.mpr this)]

lemma tri_nonneg' (q r : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r) : 0 ≤ triangularCost q r :=
  div_nonneg (sq_nonneg _) (by linarith)

lemma sparse_alg (q D E π Wp Wm : ℝ) (hq0 : 0 < q) (hπp : 0 < π) (hD : 0 < D) (hE : 0 ≤ E)
    (hab : π ≤ (q-D)/q) (hDq : D < q) (hcond : (q-D)/q * D ≤ E * (1 - (q-D)/q))
    (hWp : E^2/π ≤ Wp) (hWm : D^2/(1-π) ≤ Wm) :
    D*q + E^2*q/(q-D) ≤ Wp + Wm := by
  have hb : (q-D)/q < 1 := by rw [div_lt_one hq0]; linarith
  have := mono_aux D E π ((q-D)/q) hπp hab hb hD.le hE hcond
  have e1 : D^2/(1-(q-D)/q) = D*q := by
    have hden : 1-(q-D)/q = D/q := by field_simp; ring
    rw [hden, div_eq_iff (by positivity)]; field_simp
  have e2 : E^2/((q-D)/q) = E^2*q/(q-D) := by
    have : q - D ≠ 0 := by linarith
    field_simp
  rw [e1, e2] at this
  linarith

/-- Per-coordinate preparation (§6.1): a prepared two-point law with no smaller excess,
no larger triangular cost and no larger collision cost. -/
lemma coord (q r w e d : ℝ) (hq : 0 ≤ q) (h : ScalarMoments q r w e d) :
    ∃ lo hi p : ℝ, HeadPrepared q lo hi p ∧ e ≤ tpExcess q lo hi p ∧
      triangularCost q (tpMean lo hi p) ≤ triangularCost q r ∧
      collisionCost q (tpDisp q lo hi p) ≤ collisionCost q w := by
  obtain ⟨π, Wp, Wm, hπ0, hπ1, hWp, hWm, hw, hep, hdm, hdq, heq, hr, hd0, he0⟩ :=
    momentFacts q r w e d hq h
  have hr0 : 0 ≤ r := by nlinarith [mul_nonneg hq hπ0]
  have hTr := tri_nonneg' q r hq hr0
  -- deterministic case d = 0
  rcases eq_or_lt_of_le hd0 with hd | hd
  · subst hd
    refine ⟨q+e, q+e, 1, ⟨by linarith, le_refl _, zero_le_one, le_refl _, ?_, Or.inl ⟨rfl, rfl⟩⟩,
      ?_, ?_, ?_⟩
    · unfold tpMean; linarith
    · unfold tpExcess; rw [max_eq_left (by linarith)]; simp
    · unfold tpMean; rw [hr]; simp
    · apply col_mono' _ _ _ (by unfold tpDisp; positivity)
      unfold tpDisp; simp
      have : e^2 ≤ Wp := by nlinarith
      nlinarith
  have hq0 : 0 < q := by nlinarith
  rcases le_total d e with hde | hde
  · -- case A: r ≥ q
    have he : 0 < e := lt_of_lt_of_le hd hde
    have hπp : 0 < π := by
      rcases eq_or_lt_of_le hπ0 with h' | h'
      · rw [← h'] at hep; nlinarith
      · exact h'
    have hπl : π < 1 := by
      by_contra hc
      have : π = 1 := le_antisymm hπ1 (not_lt.mp hc)
      rw [this] at hdm; nlinarith
    have hWp' : e^2/π ≤ Wp := by rw [div_le_iff₀ hπp]; linarith
    have hWm' : d^2/(1-π) ≤ Wm := by rw [div_le_iff₀ (by linarith)]; linarith
    rcases le_total (d+e) q with hs | hs
    · -- local law
      set s := d + e with hs_def
      have hs0 : 0 < s := by linarith
      refine ⟨q - s, q + s, e/s, ⟨by linarith, by linarith, by positivity,
        (div_le_one hs0).2 (by linarith), ?_, Or.inr (Or.inl ⟨hq0, ?_, ?_, by linarith, by ring⟩)⟩,
        ?_, ?_, ?_⟩
      · unfold tpMean; field_simp; nlinarith
      · rw [le_div_iff₀ hs0]; linarith
      · rw [div_lt_one hs0]; linarith
      · unfold tpExcess
        rw [max_eq_right (by linarith), max_eq_left (by linarith)]
        field_simp; ring_nf; linarith
      · have : tpMean (q - s) (q + s) (e/s) = r := by
          unfold tpMean; field_simp; rw [hr]; ring
        rw [this]
      · apply col_mono' _ _ _ (by unfold tpDisp; have : e/s ≤ 1 := (div_le_one hs0).2 (by linarith)
                                  have : 0 ≤ e/s := by positivity
                                  nlinarith [sq_nonneg (q-s-q), sq_nonneg (q+s-q)])
        have hd' : tpDisp q (q - s) (q + s) (e/s) = s^2 := by unfold tpDisp; ring
        rw [hd', hw]
        have := key_cs π d e hπp hπl
        linarith
    · -- sparse law
      have hdq' : d < q := by nlinarith
      have hqd : 0 < q - d := by linarith
      refine ⟨0, r*q/(q-d), (q-d)/q, ⟨le_refl _, by positivity, by positivity,
        (div_le_one hq0).2 (by linarith), ?_, Or.inr (Or.inr ⟨hq0, by positivity, ?_, rfl, ?_⟩)⟩,
        ?_, ?_, ?_⟩
      · unfold tpMean; field_simp; nlinarith
      · rw [div_lt_one hq0]; linarith
      · rw [le_div_iff₀ hqd]; nlinarith
      · unfold tpExcess
        have h2 : 2*q ≤ r*q/(q-d) := by rw [le_div_iff₀ hqd]; nlinarith
        rw [max_eq_right (by linarith), max_eq_left (by linarith)]
        field_simp; rw [hr]; ring_nf; nlinarith
      · have : tpMean 0 (r*q/(q-d)) ((q-d)/q) = r := by
          unfold tpMean; field_simp; ring
        rw [this]
      · have hdisp : tpDisp q 0 (r*q/(q-d)) ((q-d)/q) = d*q + e^2*q/(q-d) := by
          unfold tpDisp; rw [hr]; field_simp; ring
        rw [hdisp]
        apply col_mono' _ _ _ (by positivity)
        have hb : (q-d)/q < 1 := by rw [div_lt_one hq0]; linarith
        have hab : π ≤ (q-d)/q := by rw [le_div_iff₀ hq0]; linarith
        have := mono_aux d e π ((q-d)/q) hπp hab hb hd0 he0 (by
          field_simp; nlinarith)
        have e1 : d^2/(1-(q-d)/q) = d*q := by
          have hden : 1-(q-d)/q = d/q := by field_simp; ring
          rw [hden, div_eq_iff (by positivity)]; field_simp
        have e2 : e^2/((q-d)/q) = e^2*q/(q-d) := by field_simp
        rw [e1, e2] at this
        rw [hw]; linarith
  · -- case B: r < q (or e ≤ d); project the mean up to q keeping the excess
    rcases eq_or_lt_of_le he0 with he | he
    · subst he
      refine ⟨q, q, 1, ⟨hq, le_refl _, zero_le_one, le_refl _, ?_, Or.inl ⟨rfl, rfl⟩⟩,
        ?_, ?_, ?_⟩
      · unfold tpMean; linarith
      · unfold tpExcess; simp
      · unfold tpMean triangularCost; simp; exact hTr
      · apply col_mono' _ _ _ (le_of_eq (by unfold tpDisp; simp))
        rw [hw]; unfold tpDisp; simp; linarith
    have hπp : 0 < π := by
      rcases eq_or_lt_of_le hπ0 with h' | h'
      · rw [← h'] at hep; nlinarith
      · exact h'
    have hπl : π < 1 := by
      by_contra hc
      have : π = 1 := le_antisymm hπ1 (not_lt.mp hc)
      rw [this] at hdm; nlinarith
    have hWp' : e^2/π ≤ Wp := by rw [div_le_iff₀ hπp]; linarith
    have hWm' : e^2/(1-π) ≤ Wm := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [pow_le_pow_left₀ he0 hde 2]
    have hTq : triangularCost q q = 0 := by unfold triangularCost; simp
    rcases le_total (2*e) q with hs | hs
    · refine ⟨q - 2*e, q + 2*e, 1/2, ⟨by linarith, by linarith, by norm_num, by norm_num, ?_,
        Or.inr (Or.inl ⟨hq0, le_refl _, by norm_num, by linarith, by ring⟩)⟩, ?_, ?_, ?_⟩
      · unfold tpMean; linarith
      · unfold tpExcess
        rw [max_eq_right (by linarith), max_eq_left (by linarith)]; linarith
      · have : tpMean (q - 2*e) (q + 2*e) (1/2) = q := by unfold tpMean; ring
        rw [this, hTq]; exact hTr
      · have hd' : tpDisp q (q - 2*e) (q + 2*e) (1/2) = (e+e)^2 := by unfold tpDisp; ring
        rw [hd']
        apply col_mono' _ _ _ (by positivity)
        have := key_cs π e e hπp hπl
        rw [hw]; linarith
    · have heq' : e < q := by nlinarith
      have hqe : 0 < q - e := by linarith
      have h2 : 2*q ≤ q*q/(q-e) := by
        rw [le_div_iff₀ hqe]; nlinarith [mul_nonneg hq0.le (by linarith : (0:ℝ) ≤ 2*e - q)]
      have hmean : tpMean 0 (q*q/(q-e)) ((q-e)/q) = q := by
        unfold tpMean; field_simp; ring
      have hx : (q - e) / q * (q * q / (q - e) - q) = e := by field_simp; ring
      refine ⟨0, q*q/(q-e), (q-e)/q, ⟨le_refl _, by positivity, by positivity,
        (div_le_one hq0).2 (by linarith), hmean.ge, Or.inr (Or.inr ⟨hq0, by positivity, ?_, rfl, h2⟩)⟩,
        ?_, ?_, ?_⟩
      · rw [div_lt_one hq0]; linarith
      · unfold tpExcess
        rw [max_eq_right (by linarith), max_eq_left (by linarith), hx]; simp
      · rw [hmean, hTq]; exact hTr
      · have hdisp : tpDisp q 0 (q*q/(q-e)) ((q-e)/q) = e*q + e^2*q/(q-e) := by
          unfold tpDisp; field_simp; ring
        rw [hdisp]
        apply col_mono' _ _ _ (by positivity)
        have hab : π ≤ (q-e)/q := by
          rw [le_div_iff₀ hq0]
          have h3 : q*(1-π) = q - π*q := by ring
          linarith only [hdq, hde, h3]
        have h12 : (q-e)/q ≤ 1/2 := by rw [div_le_iff₀ hq0]; linarith only [hs]
        have h12' := mul_nonneg he0 (show (0:ℝ) ≤ 1 - 2*((q-e)/q) by linarith only [h12])
        have := sparse_alg q e e π Wp Wm hq0 hπp he he0 hab heq' (by linarith only [h12']) hWp' hWm'
        rw [hw]; linarith

end HPWork

open IdentityTesting39.ExactRadius in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε n j : ℝ) (i₀ : ι)
    (x : MomentFamily ι) (hq : ProbabilityVector q) (hn : 0 < n)
    (hx : x ∈ feasibleMoments q ε (.excess i₀)) (hj : objective q (.excess i₀) n x ≤ j) :
    ∃ lo hi p : ι → ℝ, HeadPreparedFamily q ε n j i₀ lo hi p := by
  obtain ⟨hmom, hr0, -, -, hexc⟩ := hx
  have hI : quadraticCoords (Branch.excess i₀) = Finset.univ.erase i₀ := rfl
  have hq0 : ∀ i, 0 ≤ q i := hq.1
  have hc : ∀ i, ∃ t : ℝ × ℝ × ℝ, i ≠ i₀ →
      (HeadPrepared (q i) t.1 t.2.1 t.2.2 ∧ x i 2 ≤ tpExcess (q i) t.1 t.2.1 t.2.2 ∧
        triangularCost (q i) (tpMean t.1 t.2.1 t.2.2) ≤ triangularCost (q i) (x i 0) ∧
        collisionCost (q i) (tpDisp (q i) t.1 t.2.1 t.2.2) ≤ collisionCost (q i) (x i 1)) := by
    intro i
    by_cases hi : i = i₀
    · exact ⟨(0,0,0), fun h => absurd hi h⟩
    · have hm : i ∈ quadraticCoords (Branch.excess i₀) := by
        rw [hI]; exact Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩
      obtain ⟨lo, hi', p, h1, h2, h3, h4⟩ :=
        HPWork.coord (q i) (x i 0) (x i 1) (x i 2) (x i 3) (hq0 i) (hmom i hm)
      exact ⟨(lo, hi', p), fun _ => ⟨h1, h2, h3, h4⟩⟩
  choose t ht using hc
  refine ⟨fun i => (t i).1, fun i => (t i).2.1, fun i => (t i).2.2, ?_, ?_, ?_, ?_⟩
  · intro i hi; exact (ht i hi).1
  · have hexc' : ε ≤ ∑ i ∈ Finset.univ.erase i₀, x i 2 := hexc
    refine le_trans hexc' (Finset.sum_le_sum fun i hi => ?_)
    exact (ht i (Finset.ne_of_mem_erase hi)).2.1
  · have h1 : ∑ i ∈ Finset.univ.erase i₀, triangularCost (q i) (tpMean (t i).1 (t i).2.1 (t i).2.2)
        ≤ ∑ i ∈ Finset.univ.erase i₀, triangularCost (q i) (x i 0) :=
      Finset.sum_le_sum fun i hi => (ht i (Finset.ne_of_mem_erase hi)).2.2.1
    have h2 : ∑ i ∈ Finset.univ.erase i₀, triangularCost (q i) (x i 0) ≤ meanCost q x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun i _ _ => HPWork.tri_nonneg' _ _ (hq0 i) (hr0 i))
    have h3 : n * meanCost q x ≤ j := le_trans (le_max_left _ _) hj
    calc n * _ ≤ n * meanCost q x :=
          mul_le_mul_of_nonneg_left (le_trans h1 h2) hn.le
      _ ≤ j := h3
  · have h1 : ∑ i ∈ Finset.univ.erase i₀,
          collisionCost (q i) (tpDisp (q i) (t i).1 (t i).2.1 (t i).2.2)
        ≤ quadraticCost q (.excess i₀) x := by
      unfold quadraticCost; rw [hI]
      exact Finset.sum_le_sum fun i hi => (ht i (Finset.ne_of_mem_erase hi)).2.2.2
    have h3 : n^2 * quadraticCost q (.excess i₀) x ≤ j := le_trans (le_max_right _ _) hj
    calc n^2 * _ ≤ n^2 * quadraticCost q (.excess i₀) x :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ j := h3
