-- Prove2me | solution 1 for RefractedLevy2010.Bridges.monotoneFeedbackLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:29:50.127283+00:00
-- url     : https://prove2.me/submissions/bdffa927-ca83-4323-a517-ca9f571535e2

import Mathlib
import Theorems.hex_9c.hex_ea.Thm_RefractedLevy2010_Bridges_orderedFeedbackComparison
import Theorems.hex_50.hex_80.Thm_RefractedLevy2010_Bridges_positiveDriftNoLevelOccupation

-- The comparison used below is the independently published ordered-feedback inequality.

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

theorem solution (F : ℝ → ℝ) (δ d b : ℝ) (hδ : 0 ≤ δ) (hd : δ < d)
    (hF : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), HasDerivAt F d t)
    (V r : ℕ → ℝ → ℝ) (hVm : ∀ n, Measurable (V n)) (hrm : ∀ n, Measurable (r n))
    (hrx : ∀ n, Monotone (r n)) (hrn : ∀ z, Monotone (fun n => r n z))
    (hR : ∀ n z, 0 ≤ r n z ∧ r n z ≤ 1)
    (hrlim : ∀ z, Tendsto (fun n => r n z) atTop (𝓝 (if b < z then (1 : ℝ) else 0)))
    (heq : ∀ n t, 0 ≤ t → V n t = F t - δ * ∫ s in (0 : ℝ)..t, r n (V n s)) :
    ∃ U : ℝ → ℝ, Measurable U ∧ (∀ t ≥ 0, Tendsto (fun n => V n t) atTop (𝓝 (U t))) ∧
      (∀ t ≥ 0, U t = F t - δ * ∫ s in (0 : ℝ)..t, if b < U s then (1 : ℝ) else 0) := by
  classical
  have hI (n : ℕ) (l u : ℝ) : IntervalIntegrable (fun s => r n (V n s)) volume l u :=
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
      ((hrm n).comp (hVm n)).aestronglyMeasurable (Eventually.of_forall fun s => by
        simpa only [Real.norm_eq_abs,abs_of_nonneg (hR n (V n s)).1,abs_one] using (hR n (V n s)).2)
  have hAnti (t : ℝ) (ht : 0 ≤ t) : Antitone (fun n => V n t) := by
    intro n m hnm
    exact RefractedLevy2010.Bridges.orderedFeedbackComparison
      F (V n) (V m) (r n) (r m) (hrx n) (fun z => hrn z hnm)
      δ t hδ ht (hI n) (hI m) (fun s hs => heq n s hs.1)
      (fun s hs => heq m s hs.1) t ⟨ht,le_rfl⟩
  have hBound (n : ℕ) (t s : ℝ) (ht : 0 ≤ t) (hs : t ≤ s) :
      (F s-V n s)-(F t-V n t) ≤ δ*(s-t) := by
    have hi : (∫ z in t..s, r n (V n z)) ≤ ∫ _z in t..s, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hs (hI n t s) intervalIntegrable_const
        (fun z _ => (hR n (V n z)).2)
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_one] at hi
    have hc := intervalIntegral.integral_interval_sub_left (hI n 0 s) (hI n 0 t)
    have hh := mul_le_mul_of_nonneg_left hi hδ
    rw [← hc] at hh
    rw [heq n s (ht.trans hs),heq n t ht]
    linarith
  have hLower (t : ℝ) (ht : 0 ≤ t) : BddBelow (range fun n => V n t) := by
    refine ⟨F t-δ*t,?_⟩
    rintro _ ⟨n,rfl⟩
    have hb := hBound n 0 t le_rfl ht
    have hb0 : F 0-V n 0 = 0 := by simp [heq n 0 le_rfl]
    rw [hb0,sub_zero,sub_zero] at hb
    linarith
  let U : ℝ → ℝ := fun t => if 0 ≤ t then ⨅ n, V n t else 0
  have hU (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun n => V n t) atTop (𝓝 (U t)) := by
    simpa only [U,if_pos ht] using tendsto_atTop_ciInf (hAnti t ht) (hLower t ht)
  have hUm : Measurable U := by
    let f : ℕ → ℝ → ℝ := fun n t => if 0 ≤ t then V n t else 0
    refine measurable_of_tendsto_metrizable (f := f)
      (fun n => (hVm n).ite measurableSet_Ici measurable_const)
      (tendsto_pi_nhds.mpr fun t => ?_)
    by_cases ht : 0 ≤ t
    · simpa only [f,if_pos ht] using hU t ht
    · simpa [f,U,ht] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  let C : ℝ → ℝ := fun t => F t-U t
  have hC (t s : ℝ) (ht : 0 ≤ t) (hs : t ≤ s) : C s-C t ≤ δ*(s-t) :=
    le_of_tendsto (((hU s (ht.trans hs)).const_sub (F s)).sub ((hU t ht).const_sub (F t)))
      (Eventually.of_forall fun n => hBound n t s ht hs)
  have hn : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), U t ≠ b := by
    simpa only [C,sub_sub_cancel] using RefractedLevy2010.Bridges.positiveDriftNoLevelOccupation
      F C d δ b hd hC hF
  refine ⟨U,hUm,hU,fun t ht => ?_⟩
  have hdct : Tendsto (fun n => ∫ s in (0 : ℝ)..t, r n (V n s)) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, if b < U s then (1 : ℝ) else 0)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => (1 : ℝ))
    · exact Eventually.of_forall fun n => ((hrm n).comp (hVm n)).aestronglyMeasurable
    · exact Eventually.of_forall fun n => Eventually.of_forall fun s _ => by
        simpa only [Real.norm_eq_abs,abs_of_nonneg (hR n (V n s)).1] using (hR n (V n s)).2
    · exact intervalIntegrable_const
    · rw [uIoc_of_le ht]
      have hne := (ae_restrict_iff' measurableSet_Ioi).mp hn
      filter_upwards [hne] with s hs hs'
      have hnec := hs hs'.1
      rcases lt_or_gt_of_ne hnec with h | h
      · let z := (U s + b)/2
        have hz1 : U s < z := by dsimp [z]; linarith
        have hz2 : z < b := by dsimp [z]; linarith
        have htend := (tendsto_order.mp (hU s hs'.1.le)).2 z hz1
        have hRz := hrlim z
        rw [if_neg hz2.not_gt] at hRz
        rw [if_neg h.not_gt]
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRz
          (Eventually.of_forall fun n => (hR n _).1) (htend.mono fun n hn => hrx n hn.le)
      · let z := (U s + b)/2
        have hz1 : z < U s := by dsimp [z]; linarith
        have hz2 : b < z := by dsimp [z]; linarith
        have htend := (tendsto_order.mp (hU s hs'.1.le)).1 z hz1
        have hRz := hrlim z
        rw [if_pos hz2] at hRz
        rw [if_pos h]
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hRz tendsto_const_nhds
          (htend.mono fun n hn => hrx n hn.le) (Eventually.of_forall fun n => (hR n _).2)
  exact tendsto_nhds_unique (hU t ht)
    ((hdct.const_mul δ).const_sub (F t) |>.congr fun n => (heq n t ht).symm)
