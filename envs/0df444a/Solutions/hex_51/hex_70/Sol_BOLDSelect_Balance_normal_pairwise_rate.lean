-- Prove2me | solution 1 for BOLDSelect.Balance.normal_pairwise_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:20:50.217097+00:00
-- url     : https://prove2.me/submissions/67b4f20f-005f-49ca-b637-ac788e657bc7

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Theorems.hex_86.hex_e6.Thm_BOLDSelect_Balance_rateI_gaussian

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma g6_spos {M : ℕ} (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0) (x : Fin M) : 0 < (s x : ℝ) :=
  lt_of_le_of_ne (s x).2 (fun h => hs x (by exact_mod_cast h.symm))

lemma g6_rateD {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (x : Fin M) (u θ : ℝ) :
    rateD Fam x u θ = (u - θ) / (s x : ℝ) := by
  unfold rateD
  have hf : (fun v => (rateI Fam x v θ).toReal) = fun v => (v - θ) ^ 2 / (2 * (s x : ℝ)) := by
    funext v; rw [rateI_gaussian Fam s hs hFam, EReal.toReal_coe]
  rw [hf]
  have hd : HasDerivAt (fun v => (v - θ) ^ 2 / (2 * (s x : ℝ)))
      ((2 : ℕ) * (u - θ) ^ (2 - 1) * 1 / (2 * (s x : ℝ))) u :=
    (((hasDerivAt_id u).sub_const θ).pow 2).div_const _
  rw [hd.deriv]
  have hv := g6_spos s hs x
  field_simp
  push_cast
  ring

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (xstar x : Fin M) (α : Fin M → ℝ) (hαs : 0 < α xstar) (hαx : 0 < α x)
    (u₀ : ℝ) (hu₀ : u₀ = (α xstar / s xstar * μ xstar + α x / s x * μ x) /
      (α xstar / s xstar + α x / s x)) :
    u₀ ∈ Set.uIcc (μ x) (μ xstar) ∧
    α xstar * rateD Fam xstar u₀ (μ xstar) + α x * rateD Fam x u₀ (μ x) = 0 ∧
    α xstar * (rateI Fam xstar u₀ (μ xstar)).toReal + α x * (rateI Fam x u₀ (μ x)).toReal
      = (μ xstar - μ x) ^ 2 / (2 * ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x)) ∧
    (∀ u ∈ Set.uIcc (μ x) (μ xstar),
      (μ xstar - μ x) ^ 2 / (2 * ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x)) ≤
        α xstar * (rateI Fam xstar u (μ xstar)).toReal + α x * (rateI Fam x u (μ x)).toReal ∧
      (α xstar * (rateI Fam xstar u (μ xstar)).toReal + α x * (rateI Fam x u (μ x)).toReal
        = (μ xstar - μ x) ^ 2 / (2 * ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x)) → u = u₀)) ∧
    (μ x ≠ μ xstar → (rateI Fam xstar u₀ (μ xstar)).toReal / (rateI Fam x u₀ (μ x)).toReal
      = (α x ^ 2 / s x) / (α xstar ^ 2 / s xstar)) := by
  have hvs := g6_spos s hs xstar
  have hvx := g6_spos s hs x
  have hI : ∀ y u θ, (rateI Fam y u θ).toReal = (u - θ) ^ 2 / (2 * (s y : ℝ)) := by
    intro y u θ; rw [rateI_gaussian Fam s hs hFam, EReal.toReal_coe]
  have hD := g6_rateD Fam s hs hFam
  set A : ℝ := α xstar / s xstar with hA
  set B : ℝ := α x / s x with hB
  have hApos : 0 < A := div_pos hαs hvs
  have hBpos : 0 < B := div_pos hαx hvx
  -- the objective as a quadratic around u₀
  have hobj : ∀ u, α xstar * (rateI Fam xstar u (μ xstar)).toReal + α x * (rateI Fam x u (μ x)).toReal
      = (μ xstar - μ x) ^ 2 / (2 * ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x))
        + (A + B) / 2 * (u - u₀) ^ 2 := by
    intro u
    rw [hI, hI, hu₀, hA, hB]
    field_simp
    ring
  refine ⟨?_, ?_, ?_, fun u _ => ⟨?_, fun h => ?_⟩, fun hne => ?_⟩
  · rw [hu₀]
    rcases le_total (μ x) (μ xstar) with h | h
    · rw [Set.uIcc_of_le h]
      constructor
      · rw [le_div_iff₀ (by positivity)]; nlinarith
      · rw [div_le_iff₀ (by positivity)]; nlinarith
    · rw [Set.uIcc_of_ge h]
      constructor
      · rw [le_div_iff₀ (by positivity)]; nlinarith
      · rw [div_le_iff₀ (by positivity)]; nlinarith
  · rw [hD, hD, hu₀, hA, hB]
    field_simp
    ring
  · rw [hobj]; simp
  · rw [hobj]
    have : 0 ≤ (A + B) / 2 * (u - u₀) ^ 2 := by positivity
    linarith
  · rw [hobj] at h
    have h2 : (A + B) / 2 * (u - u₀) ^ 2 = 0 := by linarith
    have h3 : (u - u₀) ^ 2 = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exfalso; linarith
      · exact h
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3
    linarith
  · have hd : μ xstar - μ x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have e1 : u₀ - μ xstar = B * (μ x - μ xstar) / (A + B) := by
      rw [hu₀]; field_simp; ring
    have e2 : u₀ - μ x = A * (μ xstar - μ x) / (A + B) := by
      rw [hu₀]; field_simp; ring
    rw [hI, hI, e1, e2, hA, hB]
    have hd' : μ x - μ xstar ≠ 0 := fun h => hd (by linarith)
    field_simp
    ring
