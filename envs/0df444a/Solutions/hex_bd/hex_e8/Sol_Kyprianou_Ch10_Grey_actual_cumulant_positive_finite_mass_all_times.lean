-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.actual_cumulant_positive_finite_mass_all_times
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T22:17:17.172953+00:00
-- url     : https://prove2.me/submissions/4e463227-b5be-42ed-be57-f6d1ed1814ce

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

private theorem unit_laplace_strict_of_positive_finite
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (t a b : Time) (hab : a < b)
    (hp : 0 < Y.law 1 {w | Y.process t w ∈ Ioo 0 ⊤}) :
    laplace Y 1 t b < laplace Y 1 t a := by
  have hCoord := ENNReal.measurable_toReal.comp (Y.measurable_coordinate t)
  have hmeas : Measurable (fun w => expNegMass a (Y.process t w)) := by
    unfold expNegMass
    exact Measurable.ite ((measurableSet_singleton ⊤).preimage (Y.measurable_coordinate t))
      measurable_const (ENNReal.measurable_ofReal.comp ((hCoord.const_mul _).neg.exp))
  have hB (m : Mass) : expNegMass b m ≤ 1 := by
    unfold expNegMass
    split
    · simp
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg b.coe_nonneg ENNReal.toReal_nonneg)))
  have hlt : laplace Y 1 t b ≠ ⊤ := by
    letI := Y.probability 1
    exact ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono fun w => hB (Y.process t w)).trans_eq
      (by simp : (∫⁻ _ : Ω, (1 : Mass) ∂Y.law 1) = 1))
  refine lintegral_strict_mono_of_ae_le_of_ae_lt_on hmeas.aemeasurable hlt
    (Eventually.of_forall ?_) hp.ne' ?_
  · intro w
    by_cases ht : Y.process t w = ⊤
    · simp [expNegMass,ht]
    simp only [expNegMass, ht, if_false]
    exact ENNReal.ofReal_le_ofReal (Real.exp_monotone
      (neg_le_neg (mul_le_mul_of_nonneg_right (by exact_mod_cast hab.le) ENNReal.toReal_nonneg)))
  · filter_upwards [] with w hw
    change Y.process t w ∈ Ioo 0 ⊤ at hw
    simp only [expNegMass, hw.2.ne, if_false]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr
      (Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_right (by exact_mod_cast hab)
          (ENNReal.toReal_pos hw.1.ne' hw.2.ne))))

private theorem unit_cumulant_finite_mass_iff
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (u : Time → Time → Time) (hu : HasCumulant Y u) (t : Time) :
    0 < Y.law 1 {w | Y.process t w ∈ Ioo 0 ⊤} ↔ StrictMono (u t) := by
  have hU (a : Time) : laplace Y 1 t a = ENNReal.ofReal (Real.exp (-(u t a : ℝ))) := by
    rw [hu]
    simp [expNegMass]
  constructor
  · intro h a b hab
    have H := unit_laplace_strict_of_positive_finite Y t a b hab h
    rw [hU, hU] at H
    have hr := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top H
    simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), Real.exp_lt_exp, neg_lt_neg_iff] at hr
    exact_mod_cast hr
  · intro h
    by_contra! hzero
    have hm : Y.law 1 {w | Y.process t w ∈ Ioo 0 ⊤} = 0 := le_antisymm hzero zero_le
    have hae : ∀ᵐ w ∂Y.law 1, Y.process t w ∉ Ioo 0 ⊤ := ae_iff.mpr (by simpa only [not_not] using hm)
    have heq : laplace Y 1 t 1 = laplace Y 1 t 2 := by
      apply lintegral_congr_ae
      filter_upwards [hae] with w hw
      by_cases htop : Y.process t w = ⊤
      · simp [expNegMass,htop]
      have hzero' : Y.process t w = 0 := by
        by_contra hne
        exact hw ⟨zero_lt_iff.mpr hne, lt_top_iff_ne_top.mpr htop⟩
      simp [expNegMass,hzero']
    rw [hU, hU] at heq
    have he := congrArg ENNReal.toReal heq
    simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), Real.exp_eq_exp, neg_inj] at he
    exact (ne_of_lt (h (by norm_num : (1:Time) < 2))) (NNReal.eq he)

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (u : Time → Time → Time) (hu : HasCumulant Y u)
    (hS : ∀ s t θ, u (s + t) θ = u s (u t θ))
    (h0 : ∀ θ, u 0 θ = θ)
    (hLim : ∀ θ, 0 < θ → Tendsto (fun s => u s θ) (𝓝 0) (𝓝 θ))
    (t : Time) :
    0 < Y.law 1 {w | Y.process t w ∈ Ioo 0 ⊤} := by
  have he : ∀ᶠ s in 𝓝 (0 : Time), u s 1 < u s 2 :=
    (hLim 1 zero_lt_one).eventually_lt (hLim 2 (by norm_num)) (by norm_num)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨n, hn⟩ := exists_nat_gt ((t : ℝ) / ε)
  have hn' : 0 < n := by
    have hr : 0 ≤ (t : ℝ) / ε := by positivity
    exact_mod_cast hr.trans_lt hn
  let d : Time := t / n
  have hd : (d : ℝ) < ε := by
    change (t : ℝ) / (n : ℝ) < ε
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn'
    exact (div_lt_iff₀ hnR).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hn)
  have hdlt : u d 1 < u d 2 := hsub (by
    rw [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg d.coe_nonneg]
    exact hd)
  have hds : StrictMono (u d) := by
    apply (unit_cumulant_finite_mass_iff Y u hu d).mp
    by_contra! hbad
    have hzAE : ∀ᵐ w ∂Y.law 1, Y.process d w ∉ Ioo 0 ⊤ :=
      ae_iff.mpr (by simpa only [not_not] using le_antisymm hbad zero_le)
    have heq : laplace Y 1 d 1 = laplace Y 1 d 2 := by
      apply lintegral_congr_ae
      filter_upwards [hzAE] with w hw
      by_cases ht : Y.process d w = ⊤
      · simp [expNegMass,ht]
      have h0' : Y.process d w = 0 := by
        by_contra hh
        exact hw ⟨zero_lt_iff.mpr hh, lt_top_iff_ne_top.mpr ht⟩
      simp [expNegMass,h0']
    rw [hu, hu] at heq
    have hR := congrArg ENNReal.toReal heq
    simp [expNegMass, Real.exp_nonneg, Real.exp_eq_exp] at hR
    exact (ne_of_lt hdlt) hR
  have hm (k : ℕ) : StrictMono (u ((k : Time) * d)) := by
    induction k with
    | zero =>
      intro a b hab
      simpa only [Nat.cast_zero, zero_mul, h0] using hab
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      intro a b hab
      rw [hS, hS]
      exact ih (hds hab)
  have hnT : (n : Time) ≠ 0 := by exact_mod_cast hn'.ne'
  have htotal : (n : Time) * d = t := by
    simp only [d]
    rw [mul_comm, div_mul_cancel₀ _ hnT]
  exact (unit_cumulant_finite_mass_iff Y u hu t).mpr (htotal ▸ hm n)
