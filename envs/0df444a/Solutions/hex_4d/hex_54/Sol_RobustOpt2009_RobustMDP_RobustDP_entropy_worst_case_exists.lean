-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.entropy_worst_case_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:06:23.994555+00:00
-- url     : https://prove2.me/submissions/68508061-79ce-4505-8402-5a981fd6ef97

import Mathlib
import Theorems.hex_01.hex_9d.Thm_RobustOpt2009_RobustMDP_RobustDP_entropy_tilted_optimal
import Theorems.hex_b6.hex_45.Thm_RobustOpt2009_RobustMDP_RobustDP_kl_models_zero_radius

theorem solution {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (v : Fin n → ℝ) (ρ β₁ : ℝ) (hρ : 0 ≤ ρ) (hβ₁ : 0 ≤ β₁)
    (hreach : ρ ≤ ∑ j, (q j * Real.exp (β₁ * v j) / ∑ k, q k * Real.exp (β₁ * v k)) *
      Real.log ((q j * Real.exp (β₁ * v j) / ∑ k, q k * Real.exp (β₁ * v k)) / q j)) :
    ∃ β ∈ Set.Icc 0 β₁,
      IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * v j) ''
          {p | p ∈ stdSimplex ℝ (Fin n) ∧ ∑ j, p j * Real.log (p j / q j) ≤ ρ})
        (∑ j, (q j * Real.exp (β * v j) / ∑ k, q k * Real.exp (β * v k)) * v j) := by
  have hn : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hq.2; simp at this
  set Z : ℝ → ℝ := fun β => ∑ k, q k * Real.exp (β * v k) with hZ
  have hZpos : ∀ β, 0 < Z β := by
    intro β; obtain ⟨j0⟩ := hn
    exact Finset.sum_pos (fun j _ => mul_pos (hqpos j) (Real.exp_pos _)) ⟨j0, Finset.mem_univ _⟩
  set g : ℝ → ℝ := fun β => ∑ j, (q j * Real.exp (β * v j) / Z β) *
      Real.log ((q j * Real.exp (β * v j) / Z β) / q j) with hg
  -- closed form: g β = β * (∑ p v) - log Z β
  have hgform : ∀ β, g β = β * (∑ j, (q j * Real.exp (β * v j) / Z β) * v j) - Real.log (Z β) := by
    intro β
    have hl : ∀ j, Real.log ((q j * Real.exp (β * v j) / Z β) / q j) = β * v j - Real.log (Z β) := by
      intro j
      have : (q j * Real.exp (β * v j) / Z β) / q j = Real.exp (β * v j) / Z β := by
        field_simp [(hqpos j).ne']
      rw [this, Real.log_div (Real.exp_pos _).ne' (hZpos β).ne', Real.log_exp]
    simp only [hg, hl, mul_sub, Finset.sum_sub_distrib]
    have hs : ∑ j, q j * Real.exp (β * v j) / Z β * Real.log (Z β) = Real.log (Z β) := by
      rw [← Finset.sum_mul, ← Finset.sum_div]; rw [div_self (hZpos β).ne', one_mul]
    rw [hs, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hZc : Continuous Z := by
    simp only [hZ]; fun_prop
  have hgc : Continuous g := by
    have : g = fun β => β * (∑ j, (q j * Real.exp (β * v j) / Z β) * v j) - Real.log (Z β) :=
      funext hgform
    rw [this]
    refine Continuous.sub ?_ ?_
    · refine Continuous.mul continuous_id (continuous_finsetSum _ fun j _ => ?_)
      refine Continuous.mul (Continuous.div (by fun_prop) hZc fun β => (hZpos β).ne') continuous_const
    · exact Continuous.log hZc fun β => (hZpos β).ne'
  have hg0 : g 0 = 0 := by
    rw [hgform]; simp only [zero_mul, Real.exp_zero, mul_one, hZ, hq.2, Real.log_one, sub_zero]
  -- IVT
  have hρmem : ρ ∈ Set.Icc (g 0) (g β₁) := ⟨by rw [hg0]; exact hρ, hreach⟩
  obtain ⟨β, hβ, hgβ⟩ := intermediate_value_Icc hβ₁ hgc.continuousOn hρmem
  refine ⟨β, hβ, ?_⟩
  rcases eq_or_lt_of_le hβ.1 with h0 | hpos
  · -- β = 0: ρ = 0, set = {q}
    rw [← h0] at hgβ ⊢
    rw [hg0] at hgβ
    rw [← hgβ, (RobustOpt2009.RobustMDP.RobustDP.kl_models_zero_radius q hq hqpos).2]
    simp only [zero_mul, Real.exp_zero, mul_one, hq.2, div_one, Set.image_singleton]
    exact isGreatest_singleton
  · -- β > 0: tilted optimal with η = 1/β
    have hη : 0 < 1 / β := one_div_pos.mpr hpos
    have hrw : ∀ j, v j / (1 / β) = β * v j := fun j => by field_simp
    have ht := RobustOpt2009.RobustMDP.RobustDP.entropy_tilted_optimal q hq hqpos v (1 / β) ρ hη
      (by simp only [hrw]; exact hgβ)
    have hval : (1 / β) * ρ + (1 / β) * Real.log (∑ j, q j * Real.exp (v j / (1 / β))) =
        ∑ j, (q j * Real.exp (β * v j) / ∑ k, q k * Real.exp (β * v k)) * v j := by
      simp only [hrw]
      have := hgform β
      rw [hgβ] at this
      simp only [hZ] at this
      rw [this]
      field_simp
      ring
    rw [hval] at ht
    exact ht
