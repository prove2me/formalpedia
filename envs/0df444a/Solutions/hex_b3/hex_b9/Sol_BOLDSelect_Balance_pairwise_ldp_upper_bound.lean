-- Prove2me | solution 1 for BOLDSelect.Balance.pairwise_ldp_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:37:30.836729+00:00
-- url     : https://prove2.me/submissions/36025684-835e-4e3c-80c9-a2a49514e0b5

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Theorems.hex_4e.hex_bc.Thm_BOLDSelect_Balance_pairwise_logMGF_factorization
import Theorems.hex_a4.hex_e9.Thm_BOLDSelect_Balance_pairwise_chernoff_bound
import Theorems.hex_06.hex_7e.Thm_BOLDSelect_Balance_pairwise_scaled_cumulant_limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma ge9_ne_bot {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ζ : Ω → ℝ) (hζ : Measurable ζ) (l : ℝ) :
    BellWilliams2001.ThresholdPolicy.logMGF P ζ l ≠ ⊥ := by
  unfold BellWilliams2001.ThresholdPolicy.logMGF
  rw [Ne, ENNReal.log_eq_bot_iff]
  intro h
  rw [lintegral_eq_zero_iff (by fun_prop)] at h
  obtain ⟨ω, hω⟩ := h.exists
  simp at hω
  exact absurd hω (not_le.2 (Real.exp_pos _))

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (hF : ∀ x, IsProbabilityMeasure (F x))
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P F W) (x y : Fin M) (hxy : x ≠ y)
    (m₁ m₂ : ℕ → ℕ) (α₁ α₂ : ℝ) (h₁ : 0 < α₁) (h₂ : 0 < α₂)
    (hm₁ : Tendsto (fun n : ℕ => (m₁ n : ℝ) / n) atTop (𝓝 α₁))
    (hm₂ : Tendsto (fun n : ℕ => (m₂ n : ℝ) / n) atTop (𝓝 α₂))
    (γ : ℝ) (hγ : 0 ≤ γ) (hγ₁ : -γ / α₁ ∈ interior (integrableExpSet id (F x)))
    (hγ₂ : γ / α₂ ∈ interior (integrableExpSet id (F y))) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      P {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / m₁ n ≤
          (∑ k ∈ Finset.range (m₂ n), W y k ω) / m₂ n} ≤
        ENNReal.ofReal (Real.exp (n * (α₁ *
          (BellWilliams2001.ThresholdPolicy.logMGF (F x) id (-γ / α₁)).toReal +
          α₂ * (BellWilliams2001.ThresholdPolicy.logMGF (F y) id (γ / α₂)).toReal + ε))) := by
  set L := α₁ * (BellWilliams2001.ThresholdPolicy.logMGF (F x) id (-γ / α₁)).toReal +
    α₂ * (BellWilliams2001.ThresholdPolicy.logMGF (F y) id (γ / α₂)).toReal with hL
  obtain ⟨hfin, hlim⟩ := pairwise_scaled_cumulant_limit P F hF W hW x y hxy m₁ m₂ α₁ α₂ h₁ h₂
    hm₁ hm₂ (-γ) γ hγ₁ hγ₂
  have hev : ∀ᶠ n : ℕ in atTop, (BellWilliams2001.ThresholdPolicy.logMGF P
      (fun ω => -γ * ((∑ k ∈ Finset.range (m₁ n), W x k ω) / m₁ n) +
        γ * ((∑ k ∈ Finset.range (m₂ n), W y k ω) / m₂ n)) n).toReal / n < L + ε :=
    hlim.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hfin, hev, eventually_gt_atTop 0] with n hf hl hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set Λ := BellWilliams2001.ThresholdPolicy.logMGF P
      (fun ω => -γ * ((∑ k ∈ Finset.range (m₁ n), W x k ω) / m₁ n) +
        γ * ((∑ k ∈ Finset.range (m₂ n), W y k ω) / m₂ n)) n with hΛ
  -- Chernoff with slope `n γ`
  have hch := (pairwise_chernoff_bound P F W hW x y hxy (m₁ n) (m₂ n) (n * γ)
    (mul_nonneg hn'.le hγ)).2
  -- identify the Chernoff exponent with `Λ`
  obtain ⟨f1, f2, f3⟩ := pairwise_logMGF_factorization P F W hW x y hxy (m₁ n) (m₂ n)
    (n * -γ) (n * γ)
  have e0 : Λ = BellWilliams2001.ThresholdPolicy.logMGF P
      (fun ω => (n * -γ) * ((∑ k ∈ Finset.range (m₁ n), W x k ω) / m₁ n) +
        (n * γ) * ((∑ k ∈ Finset.range (m₂ n), W y k ω) / m₂ n)) 1 := by
    simp only [hΛ]
    unfold BellWilliams2001.ThresholdPolicy.logMGF
    congr 2; funext ω; congr 2; ring
  have e1 : (m₁ n : EReal) * BellWilliams2001.ThresholdPolicy.logMGF (F x) id (-(n * γ) / m₁ n) +
      (m₂ n : EReal) * BellWilliams2001.ThresholdPolicy.logMGF (F y) id (n * γ / m₂ n) = Λ := by
    rw [e0, f1, f2, f3, mul_neg, neg_div]
  rw [e1] at hch
  -- `Λ` is a real number below `n (L + ε)`
  have hΛreal : Λ = ((Λ.toReal : ℝ) : EReal) := by
    have hbot : Λ ≠ ⊥ := by
      have := hW.meas
      exact ge9_ne_bot P _ (by fun_prop) _
    exact (EReal.coe_toReal hf hbot).symm
  have hΛle : Λ.toReal ≤ n * (L + ε) := by
    rw [div_lt_iff₀ hn'] at hl; linarith
  have hlog : ENNReal.log (P {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / m₁ n ≤
      (∑ k ∈ Finset.range (m₂ n), W y k ω) / m₂ n}) ≤
      ENNReal.log (ENNReal.ofReal (Real.exp (n * (L + ε)))) := by
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
    refine hch.trans ?_
    rw [hΛreal]
    exact_mod_cast hΛle
  exact ENNReal.log_le_log_iff.1 hlog


