-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.likelihood_bisection
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:14:59.038849+00:00
-- url     : https://prove2.me/submissions/c1ffbc90-ebac-433d-80f5-d4e889f5552f

import Mathlib
import Theorems.hex_72.hex_3e.Thm_RobustOpt2009_RobustMDP_RobustDP_likelihood_worst_case

theorem solution {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (v : Fin n → ℝ) (μ₁ μ₂ ρ : ℝ) (hμ : ∀ j, v j < μ₁) (h12 : μ₁ ≤ μ₂)
    (hlo : ∑ j, q j * Real.log (q j / ((1 / ∑ k, q k / (μ₂ - v k)) * q j / (μ₂ - v j))) ≤ ρ)
    (hhi : ρ ≤ ∑ j, q j * Real.log (q j / ((1 / ∑ k, q k / (μ₁ - v k)) * q j / (μ₁ - v j)))) :
    ∃ μ ∈ Set.Icc μ₁ μ₂,
      IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * v j) ''
          {p | p ∈ stdSimplex ℝ (Fin n) ∧ (∀ j, 0 < p j) ∧ ∑ j, q j * Real.log (q j / p j) ≤ ρ})
        (μ - 1 / ∑ k, q k / (μ - v k)) := by
  have hn : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hq.2; simp at this
  obtain ⟨j0⟩ := hn
  set S : ℝ → ℝ := fun μ => ∑ k, q k / (μ - v k) with hS
  have hSpos : ∀ μ, μ₁ ≤ μ → 0 < S μ := fun μ hm =>
    Finset.sum_pos (fun k _ => div_pos (hqpos k) (by linarith [hμ k])) ⟨j0, Finset.mem_univ _⟩
  set G : ℝ → ℝ := fun μ => ∑ j, q j * Real.log (q j / ((1 / S μ) * q j / (μ - v j))) with hG
  have hGc : ContinuousOn G (Set.Icc μ₁ μ₂) := by
    have hd : ∀ j, ∀ μ ∈ Set.Icc μ₁ μ₂, μ - v j ≠ 0 := fun j μ hm => by
      have := hμ j; have := hm.1; intro h; linarith
    have hSc : ContinuousOn S (Set.Icc μ₁ μ₂) := by
      simp only [hS]
      exact continuousOn_finsetSum _ fun k _ =>
        ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const) (hd k)
    refine continuousOn_finsetSum _ fun j _ => ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.log ?_ ?_
    · refine ContinuousOn.div continuousOn_const ?_ ?_
      · refine ContinuousOn.div (ContinuousOn.mul ?_ continuousOn_const)
          (continuousOn_id.sub continuousOn_const) (hd j)
        exact ContinuousOn.div continuousOn_const hSc fun μ hm => (hSpos μ hm.1).ne'
      · intro μ hm
        have := hSpos μ hm.1; have := hqpos j; have := hd j μ hm
        positivity
    · intro μ hm
      have := hSpos μ hm.1; have := hqpos j; have := hd j μ hm
      positivity
  obtain ⟨μ, hm, hGμ⟩ := intermediate_value_Icc' h12 hGc ⟨hlo, hhi⟩
  refine ⟨μ, hm, ?_⟩
  have hvμ : ∀ j, v j < μ := fun j => lt_of_lt_of_le (hμ j) hm.1
  have hSp := hSpos μ hm.1
  have hsum : ∑ j, (1 / S μ) * q j / (μ - v j) = 1 := by
    have : ∑ j, (1 / S μ) * q j / (μ - v j) = (1 / S μ) * S μ := by
      rw [hS, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]; field_simp
  exact RobustOpt2009.RobustMDP.RobustDP.likelihood_worst_case q hq hqpos v (1 / S μ) μ ρ
    (one_div_pos.mpr hSp) hvμ hsum hGμ
