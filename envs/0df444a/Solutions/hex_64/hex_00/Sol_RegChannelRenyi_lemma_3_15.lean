-- Prove2me | solution 1 for RegChannelRenyi.lemma_3_15
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T12:58:18.900009+00:00
-- url     : https://prove2.me/submissions/24a25338-08c5-4a9c-bd93-7be6e3952da2

import Mathlib
import Definitions.hex_2c.hex_8d.Def_RegChannelRenyi_Variational

open Matrix ComplexOrder MatrixMap Filter Topology MeasureTheory

noncomputable section

lemma regChannelRenyi_tail (κ ω : ℝ → ℝ) (hκ : RegChannelRenyi.IsProbDensity κ)
    (hω : RegChannelRenyi.IsProbDensity ω) (hκpos : ∀ᵐ t, 0 < κ t) :
    Tendsto (fun n : ℕ => ∫ t, {x | (n : ℝ) * κ x < ω x}.indicator ω t) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ t, (0 : ℝ → ℝ) t := by simp
  rw [h0]
  refine tendsto_integral_of_dominated_convergence ω (fun n => ?_) hω.2.2.1 (fun n => ?_) ?_
  · exact (hω.2.2.1.indicator (measurableSet_lt (measurable_const.mul hκ.1) hω.1)).aestronglyMeasurable
  · refine Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun x _ => hω.2.1 x) t)]
    exact Set.indicator_le_self' (fun x _ => hω.2.1 x) t
  · filter_upwards [hκpos] with t ht
    obtain ⟨N, hN⟩ := exists_nat_ge (ω t / κ t)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
    rw [Set.indicator_of_notMem]
    · rfl
    simp only [Set.mem_ofPred_eq, not_lt]
    have : ω t / κ t ≤ n := hN.trans (by exact_mod_cast hn)
    rwa [div_le_iff₀ ht] at this

theorem solution (κ ω : ℝ → ℝ) (hκ : RegChannelRenyi.IsProbDensity κ)
    (hω : RegChannelRenyi.IsProbDensity ω)
    (hκpos : ∀ᵐ t, 0 < κ t) (f : ℝ → ℝ → ℝ) (hfm : ∀ s, 0 < s → Measurable (f s))
    (hf01 : ∀ s, 0 < s → ∀ t, 0 ≤ f s t ∧ f s t ≤ 1)
    (h : Tendsto (fun s => ∫ t, κ t * f s t) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s => ∫ t, ω t * f s t) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.1 (regChannelRenyi_tail κ ω hκ hω hκpos)) (ε / 2)
    (half_pos hε)
  have hn' := hn n le_rfl
  rw [Real.dist_eq, sub_zero] at hn'
  have hK : ∀ᶠ s in 𝓝[>] (0 : ℝ), dist (∫ t, κ t * f s t) 0 < ε / (2 * ((n : ℝ) + 1)) :=
    (Metric.tendsto_nhds.1 h) _ (by positivity)
  filter_upwards [hK, self_mem_nhdsWithin] with s hs hs0
  have hs0 : (0 : ℝ) < s := hs0
  rw [Real.dist_eq, sub_zero] at hs ⊢
  set A := {x | (n : ℝ) * κ x < ω x}
  have hAm : MeasurableSet A := measurableSet_lt (measurable_const.mul hκ.1) hω.1
  have hωf : Integrable (fun t => ω t * f s t) := by
    refine hω.2.2.1.mono ((hω.1.mul (hfm s hs0)).aestronglyMeasurable) (Eventually.of_forall
      fun t => ?_)
    rw [norm_mul, Real.norm_eq_abs (f s t), abs_of_nonneg (hf01 s hs0 t).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (hf01 s hs0 t).2
  have hκf : Integrable (fun t => κ t * f s t) := by
    refine hκ.2.2.1.mono ((hκ.1.mul (hfm s hs0)).aestronglyMeasurable) (Eventually.of_forall
      fun t => ?_)
    rw [norm_mul, Real.norm_eq_abs (f s t), abs_of_nonneg (hf01 s hs0 t).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (hf01 s hs0 t).2
  have hI1 : 0 ≤ ∫ t, ω t * f s t :=
    integral_nonneg fun t => mul_nonneg (hω.2.1 t) (hf01 s hs0 t).1
  have hI2 : 0 ≤ ∫ t, κ t * f s t :=
    integral_nonneg fun t => mul_nonneg (hκ.2.1 t) (hf01 s hs0 t).1
  have hle : ∫ t, ω t * f s t ≤ ∫ t, (A.indicator ω t + (n : ℝ) * (κ t * f s t)) := by
    refine integral_mono hωf ((hω.2.2.1.indicator hAm).add (hκf.const_mul _)) fun t => ?_
    have hf0 := (hf01 s hs0 t).1
    have hf1 := (hf01 s hs0 t).2
    by_cases ht : t ∈ A
    · rw [Set.indicator_of_mem ht]
      have := mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (hκ.2.1 t) hf0)
      nlinarith [hω.2.1 t]
    · rw [Set.indicator_of_notMem ht]
      simp only [A, Set.mem_ofPred_eq, not_lt] at ht
      nlinarith
  rw [integral_add (hω.2.2.1.indicator hAm) (hκf.const_mul _), integral_const_mul] at hle
  rw [abs_of_nonneg hI1]
  rw [abs_of_nonneg hI2] at hs
  rw [abs_of_nonneg (integral_nonneg fun t =>
    Set.indicator_nonneg (fun x _ => hω.2.1 x) t)] at hn'
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h3 : (n : ℝ) * ∫ t, κ t * f s t ≤ ε / 2 := by
    have hpos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
    rw [lt_div_iff₀ hpos] at hs
    nlinarith
  linarith
