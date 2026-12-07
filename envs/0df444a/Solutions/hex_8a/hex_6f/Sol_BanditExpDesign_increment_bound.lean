-- Prove2me | solution 1 for BanditExpDesign.increment_bound
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:35:04.668485+00:00
-- url     : https://prove2.me/submissions/47bd47ba-2425-4c96-925e-d81d39aafff7

import Mathlib
import Definitions.hex_0e.hex_e4.Def_StochasticBandit
import Definitions.hex_cf.hex_0b.Def_BanditPolicy
import Definitions.hex_e3.hex_92.Def_BanditExpDesign_EXP3EG

open MeasureTheory ProbabilityTheory BanditAlgorithm

namespace BanditExpDesign

lemma armMean_abs_le {K : ℕ} (ν : StochasticBandit K) (hν : RewardsBounded ν) (a : Fin K) :
    |banditArmMean ν a| ≤ 1 := by
  have hae : ∀ᵐ x ∂(ν.P a), x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [ae_iff]
    have := prob_compl_eq_zero_iff (μ := ν.P a) measurableSet_Icc |>.mpr (hν a)
    simpa [Set.compl_def] using this
  have h := norm_integral_le_of_norm_le_const (μ := ν.P a) (f := fun x : ℝ => x) (C := 1)
    (hae.mono fun x hx => by simpa [Real.norm_eq_abs, abs_le] using hx)
  simpa [banditArmMean, Real.norm_eq_abs] using h

lemma ateMartingale_eq {K n : ℕ} (ν : StochasticBandit K) (α δ : ℝ) (h : BanditHistory K n)
    (t : ℕ) (i j : Fin K) :
    ateMartingale ν α δ h t i j =
      (ipwEstimate α δ h t i - ipwEstimate α δ h t j) - (t : ℝ) * ate ν i j := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [ateMartingale, ipwEstimate, runState, initState]
  · have : (t : ℝ) ≠ 0 := by positivity
    simp only [ateMartingale, ateEstimate]
    field_simp

lemma ipw_step {K n : ℕ} (α δ : ℝ) (h : BanditHistory K n) (s : Fin n) (a : Fin K) :
    ipwEstimate α δ h ((s : ℕ) + 1) a = ipwEstimate α δ h s a +
      ((h s).2 / propensity α δ h ((s : ℕ) + 1) a) * (if (h s).1 = a then 1 else 0) := by
  simp only [ipwEstimate, runState, dif_pos s.isLt, stateStep, propensity, Nat.add_sub_cancel]
  by_cases ha : a = (h s).1
  · subst ha; simp
  · simp [ha, Ne.symm ha]

lemma term_le {K n : ℕ} [NeZero K] {α δ : ℝ} (hα : 0 ≤ α) (h : BanditHistory K n) (s : Fin n)
    (a : Fin K) (hR : |(h s).2| ≤ 1) :
    |((h s).2 / propensity α δ h ((s : ℕ) + 1) a) * (if (h s).1 = a then 1 else 0)| ≤
      1 / propensity α δ h ((s : ℕ) + 1) a := by
  have hp : 0 < propensity α δ h ((s : ℕ) + 1) a := by
    simpa [propensity] using propensity_pos (δ := δ) hα h s a
  split_ifs
  · rw [mul_one, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right hR hp.le
  · simp only [mul_zero, abs_zero]; positivity

end BanditExpDesign

open BanditExpDesign in
theorem solution {K : ℕ} [NeZero K] (hK : 2 ≤ K) {α δ : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hδ0 : 0 < δ) (hδ : δ < 2 / Real.exp 1)
    (ν : StochasticBandit K) (hν : RewardsBounded ν) {n : ℕ} (h : BanditHistory K n) (s : Fin n)
    (i j : Fin K) (hij : i ≠ j) (hR : |(h s).2| ≤ 1) :
    |ateMartingale ν α δ h ((s : ℕ) + 1) i j - ateMartingale ν α δ h (s : ℕ) i j| =
        |ipwDifference α δ h s i j - ate ν i j| ∧
      |ipwDifference α δ h s i j - ate ν i j| ≤
        2 + 1 / propensity α δ h ((s : ℕ) + 1) i + 1 / propensity α δ h ((s : ℕ) + 1) j := by
  refine ⟨?_, ?_⟩
  · congr 1
    rw [ateMartingale_eq, ateMartingale_eq, ipw_step, ipw_step, ipwDifference]
    push_cast
    ring
  · have hi := term_le (δ := δ) hα.1 h s i hR
    have hj := term_le (δ := δ) hα.1 h s j hR
    have hmi := armMean_abs_le ν hν i
    have hmj := armMean_abs_le ν hν j
    rw [ipwDifference, ate]
    calc _ ≤ |((h s).2 / propensity α δ h ((s : ℕ) + 1) i) * (if (h s).1 = i then 1 else 0)| +
          |((h s).2 / propensity α δ h ((s : ℕ) + 1) j) * (if (h s).1 = j then 1 else 0)| +
          (|banditArmMean ν i| + |banditArmMean ν j|) := by
          have e : ∀ a b c d : ℝ, |a - b - (c - d)| ≤ |a| + |b| + (|c| + |d|) := by
            intro a b c d
            calc |a - b - (c - d)| ≤ |a - b| + |c - d| := abs_sub _ _
              _ ≤ |a| + |b| + (|c| + |d|) := add_le_add (abs_sub _ _) (abs_sub _ _)
          exact e _ _ _ _
      _ ≤ _ := by linarith
