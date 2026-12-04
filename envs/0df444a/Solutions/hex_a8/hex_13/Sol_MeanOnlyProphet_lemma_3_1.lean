-- Prove2me | solution 1 for MeanOnlyProphet.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T20:43:37.584781+00:00
-- url     : https://prove2.me/submissions/af33a9db-7599-428a-bd4c-5e97027783f2

import Mathlib
import Definitions.hex_53.hex_2a.Def_MeanOnlyProphet_Tinf

open MeasureTheory MeanOnlyProphet

theorem solution (q : ℝ → ℝ) (hq0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q t)
    (hqm : MonotoneOn q (Set.Icc 0 1)) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ kfun (toRate q) t ∧ kfun (toRate q) t ≤ survS (toRate q) t ∧
      survS (toRate q) t ≤ 1 := by
  set I : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, q u with hI
  have hqint : IntegrableOn q (Set.Icc 0 1) := hqm.integrableOn_isCompact isCompact_Icc
  have hS : ∀ s ∈ Set.Icc (0 : ℝ) 1, survS (toRate q) s = Real.exp (-I s) := by
    intro s hs
    have hint : IntegrableOn q (Set.Ioc 0 s) :=
      hqint.mono_set (fun u hu => ⟨hu.1.le, hu.2.trans hs.2⟩)
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 s)] q :=
      ae_restrict_of_forall_mem measurableSet_Ioc
        (fun u hu => hq0 u ⟨hu.1.le, hu.2.trans hs.2⟩)
    have h0 : 0 ≤ ∫ u in Set.Ioc 0 s, q u :=
      setIntegral_nonneg measurableSet_Ioc (fun u hu => hq0 u ⟨hu.1.le, hu.2.trans hs.2⟩)
    unfold survS eNeg toRate
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    simp only [ENNReal.ofReal_ne_top, if_false, ENNReal.toReal_ofReal h0]
    rw [hI]
    simp only
    rw [intervalIntegral.integral_of_le hs.1]
  have hIc : ContinuousOn I (Set.Icc 0 1) := by
    have := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1)
      (f := q) (μ := volume) (by rwa [Set.uIcc_of_le zero_le_one])
    rwa [Set.uIcc_of_le zero_le_one] at this
  have hEc : ContinuousOn (fun s => Real.exp (-I s)) (Set.Icc 0 1) :=
    (hIc.neg).rexp
  have hEint : ∀ a b, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      IntervalIntegrable (fun s => Real.exp (-I s)) volume a b := by
    intro a b ha hb
    apply ContinuousOn.intervalIntegrable
    exact hEc.mono (Set.uIcc_subset_Icc ha hb)
  have hA : ∀ a ∈ Set.Icc (0 : ℝ) 1, areaA (toRate q) a = ∫ s in a..1, Real.exp (-I s) := by
    intro a ha
    unfold areaA
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ha.2] at hs
    exact hS s ⟨ha.1.trans hs.1, hs.2⟩
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hqt : 0 ≤ q t := hq0 t ht
  have hqT : toRate q t ≠ ⊤ := ENNReal.ofReal_ne_top
  have hqR : (toRate q t).toReal = q t := ENNReal.toReal_ofReal hqt
  have hk : kfun (toRate q) t =
      Real.exp (-I t) - q t * (∫ s in t..1, Real.exp (-I s)) -
        (∫ s in (0 : ℝ)..1, Real.exp (-I s)) * Real.exp (-q t) := by
    unfold kfun qTimesA eNeg
    rw [if_neg hqT, if_neg hqT, hqR, hS t ht, hA t ht, hA 0 h01]
  have hAt0 : 0 ≤ ∫ s in t..1, Real.exp (-I s) :=
    intervalIntegral.integral_nonneg ht.2 (fun s _ => (Real.exp_pos _).le)
  have hA00 : 0 ≤ ∫ s in (0 : ℝ)..1, Real.exp (-I s) :=
    intervalIntegral.integral_nonneg zero_le_one (fun s _ => (Real.exp_pos _).le)
  refine ⟨?_, ?_, ?_⟩
  · -- I s - I t ≥ q t (s - t) for s ∈ [t, 1]
    have hdiff : ∀ s ∈ Set.Icc t 1, q t * (s - t) ≤ I s - I t := by
      intro s hs
      have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.trans hs.1, hs.2⟩
      have hsub : I s - I t = ∫ u in t..s, q u := by
        rw [hI]
        simp only
        rw [intervalIntegral.integral_interval_sub_left]
        · exact (hqint.mono_set (Set.uIcc_subset_Icc h01 hsI)).intervalIntegrable
        · exact (hqint.mono_set (Set.uIcc_subset_Icc h01 ht)).intervalIntegrable
      rw [hsub]
      have := intervalIntegral.integral_mono_on hs.1 (f := fun _ => q t) (g := q)
        intervalIntegrable_const
        ((hqint.mono_set (Set.uIcc_subset_Icc ht hsI)).intervalIntegrable)
        (fun u hu => hqm ht ⟨ht.1.trans hu.1, hu.2.trans hs.2⟩ hu.1)
      simpa [mul_comm] using this
    -- I t ≤ q t * t
    have hIt : I t ≤ q t * t := by
      have := intervalIntegral.integral_mono_on ht.1 (f := q) (g := fun _ => q t)
        ((hqint.mono_set (Set.uIcc_subset_Icc h01 ht)).intervalIntegrable)
        intervalIntegrable_const
        (fun u hu => hqm ⟨hu.1, hu.2.trans ht.2⟩ ht hu.2)
      simpa [hI, mul_comm] using this
    -- q t * A(t) ≤ S(t) (1 - e^{-q t (1 - t)})
    have hkey : q t * (∫ s in t..1, Real.exp (-I s)) ≤
        Real.exp (-I t) * (1 - Real.exp (-(q t * (1 - t)))) := by
      have hle : (∫ s in t..1, Real.exp (-I s)) ≤
          ∫ s in t..1, Real.exp (-I t) * Real.exp (-(q t * (s - t))) := by
        apply intervalIntegral.integral_mono_on ht.2 (hEint t 1 ht h11)
        · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
        · intro s hs
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          linarith [hdiff s hs]
      have hcalc : q t * ∫ s in t..1, Real.exp (-I t) * Real.exp (-(q t * (s - t))) =
          Real.exp (-I t) * (1 - Real.exp (-(q t * (1 - t)))) := by
        have hderiv : ∀ x ∈ Set.uIcc t 1,
            HasDerivAt (fun s => -Real.exp (-(q t * (s - t))))
              (q t * Real.exp (-(q t * (x - t)))) x := by
          intro x _
          have h1 : HasDerivAt (fun s => -(q t * (s - t))) (-(q t * 1)) x :=
            (((hasDerivAt_id x).sub_const t).const_mul (q t)).neg
          have h2 := (h1.exp).neg
          rw [show -(Real.exp (-(q t * (x - t))) * -(q t * 1)) =
            q t * Real.exp (-(q t * (x - t))) by ring] at h2
          exact h2
        have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (Continuous.intervalIntegrable (by fun_prop) _ _)
        rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (q t), mul_assoc,
          ← intervalIntegral.integral_const_mul, hFTC]
        simp
        ring
      calc q t * (∫ s in t..1, Real.exp (-I s))
          ≤ q t * ∫ s in t..1, Real.exp (-I t) * Real.exp (-(q t * (s - t))) :=
            mul_le_mul_of_nonneg_left hle hqt
        _ = _ := hcalc
    -- A(0) ≤ 1
    have hA01 : (∫ s in (0 : ℝ)..1, Real.exp (-I s)) ≤ 1 := by
      have := intervalIntegral.integral_mono_on zero_le_one (hEint 0 1 h01 h11)
        (intervalIntegrable_const (c := (1 : ℝ)))
        (fun s hs => by
          rw [Real.exp_le_one_iff, neg_nonpos]
          exact intervalIntegral.integral_nonneg hs.1 (fun u hu => hq0 u ⟨hu.1, hu.2.trans hs.2⟩))
      simpa using this
    -- e^{-q t} ≤ S(t) e^{-q t (1 - t)}
    have hexp : Real.exp (-q t) ≤ Real.exp (-I t) * Real.exp (-(q t * (1 - t))) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    rw [hk]
    have hE : 0 ≤ Real.exp (-q t) := (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_right hA01 hE]
  · rw [hk]
    have : 0 ≤ q t * ∫ s in t..1, Real.exp (-I s) := mul_nonneg hqt hAt0
    have : 0 ≤ (∫ s in (0 : ℝ)..1, Real.exp (-I s)) * Real.exp (-q t) :=
      mul_nonneg hA00 (Real.exp_pos _).le
    rw [hS t ht]
    linarith
  · unfold survS eNeg
    split_ifs
    · exact zero_le_one
    · rw [Real.exp_le_one_iff, neg_nonpos]
      exact ENNReal.toReal_nonneg
