-- Prove2me | solution 1 for SocialLearningInefficiency.Main.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:57:39.042194+00:00
-- url     : https://prove2.me/submissions/4fb36651-ea1e-4407-8d86-a8cf1c87205e

import Definitions.hex_c8.hex_97.Def_SocialLearningInefficiency_Main_SymmetricPrivateBeliefs
import Definitions.hex_d8.hex_d1.Def_SocialLearningInefficiency_Main_TailRegular

noncomputable section
open SocialLearningInefficiency.Main MeasureTheory Set Filter
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {m : Model Ω} {α : ℝ}

private lemma hmono (m : Model Ω) : Monotone (highCDF m) := by
  intro x y h
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω => le_trans hω h)

private lemma lmono (m : Model Ω) : Monotone (lowCDF m) := by
  intro x y h
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω => le_trans hω h)

private lemma fmono (m : Model Ω) : Monotone (unconditionalCDF m) := by
  intro x y h
  exact div_le_div_of_nonneg_right (add_le_add (hmono m h) (lmono m h)) (by norm_num)

private lemma fnonneg (m : Model Ω) (x : ℝ) : 0 ≤ unconditionalCDF m x := by
  unfold unconditionalCDF highCDF lowCDF
  positivity

private lemma fcont (hc : ContinuousPrivateCDFs m) : Continuous (unconditionalCDF m) :=
  (hc.1.add hc.2).div_const _

private lemma low_bounds (hb : BayesConsistentPrivateBeliefs m) {q : ℝ} (hq : 0 < q)
    (hq' : q ≤ 1 / 2) : unconditionalCDF m q ≤ lowCDF m q ∧
    lowCDF m q ≤ 2 * unconditionalCDF m q ∧ highCDF m q ≤ 2 * q * unconditionalCDF m q := by
  obtain ⟨e, f⟩ := hb.2 q ⟨hq.le, by linarith⟩
  have hI := intervalIntegral.integral_nonneg_of_forall (μ := volume) hq.le (fnonneg m)
  have H : 0 ≤ highCDF m q := ENNReal.toReal_nonneg
  have E : 2 * unconditionalCDF m q = highCDF m q + lowCDF m q := by
    unfold unconditionalCDF; ring
  have h := mul_le_mul_of_nonneg_right hq' (fnonneg m q)
  exact ⟨by linarith, by linarith, by linarith⟩

theorem solution {Ω : Type*} [MeasurableSpace Ω] (m : Model Ω) (α : ℝ)
    (hcont : ContinuousPrivateCDFs m)
    (hbayes : BayesConsistentPrivateBeliefs m)
    (hsymm : SymmetricPrivateBeliefs m)
    (htail : TailRegular m α) :
    PowerTailAtZero (lowCDF m) α ∧ PowerTailAtZero (highCDF m) (α + 1) := by
  obtain ⟨ha, c, C, δ, hc, hcC, hd, ht⟩ := htail
  have hC := hc.trans_le hcC
  let b := c / (2 * C)
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2*C)).mpr (by linarith)
  let t := b ^ (1 / α)
  have ht0 : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1 := Real.rpow_le_one hb.le hb' (by positivity)
  have htp : C * t ^ α = c / 2 := by
    unfold t
    rw [← Real.rpow_mul hb.le, div_mul_cancel₀ _ ha.ne', Real.rpow_one]
    unfold b; field_simp
  constructor
  · refine ⟨c, 2*C, min δ (1/2), hc, by linarith, by positivity, ?_⟩
    intro q hq hq'
    obtain ⟨h, h'⟩ := ht q hq (lt_min_iff.mp hq').1
    obtain ⟨u, v, -⟩ := low_bounds hbayes hq (lt_min_iff.mp hq').2.le
    exact ⟨h.trans u, by linarith⟩
  refine ⟨t*c, 2*C, min δ (1/2), by positivity, by nlinarith, by positivity, ?_⟩
  intro q hq hq'
  obtain ⟨hδ, hhalf⟩ := lt_min_iff.mp hq'
  obtain ⟨h, h'⟩ := ht q hq hδ
  change t*c * q ^ (α+1) ≤ _ ∧ _ ≤ 2*C * q ^ (α+1)
  change c * q ^ α ≤ unconditionalCDF m q at h
  change unconditionalCDF m q ≤ C * q ^ α at h'
  rw [Real.rpow_add_one hq.ne']
  have hle : t*q ≤ q := mul_le_of_le_one_left hq.le ht1
  have hsmall := (ht (t*q) (by positivity) (hle.trans_lt hδ)).2
  change unconditionalCDF m (t*q) ≤ C * (t*q) ^ α at hsmall
  rw [Real.mul_rpow ht0.le hq.le, ← mul_assoc, htp] at hsmall
  have bound (a x : ℝ) (hax : a ≤ x) :
      (∫ u in a..x, unconditionalCDF m u) ≤ (x - a) * unconditionalCDF m x := by
    have hcmp := intervalIntegral.integral_mono_on hax
      ((fcont hcont).intervalIntegrable a x (μ := volume))
      (intervalIntegrable_const (c := unconditionalCDF m x)) (fun u hu => fmono m hu.2)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hcmp
  have hi := intervalIntegral.integral_add_adjacent_intervals
    ((fcont hcont).intervalIntegrable 0 (t*q) (μ := volume))
    ((fcont hcont).intervalIntegrable (t*q) q)
  have e := (hbayes.2 q ⟨hq.le, by linarith⟩).1
  have k := (low_bounds hbayes hq hhalf.le).2.2
  constructor
  · linarith [bound 0 (t*q) (by positivity), bound (t*q) q hle,
      mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ t*q),
      mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ t*q)]
  · linarith [mul_le_mul_of_nonneg_left h' hq.le]
