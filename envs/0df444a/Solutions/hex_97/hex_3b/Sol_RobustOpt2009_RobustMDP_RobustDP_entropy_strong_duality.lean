-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.entropy_strong_duality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:11:44.877874+00:00
-- url     : https://prove2.me/submissions/6d0e22f3-da79-4c84-917f-a7ece1f18c16

import Mathlib
import Theorems.hex_01.hex_9d.Thm_RobustOpt2009_RobustMDP_RobustDP_entropy_tilted_optimal
import Theorems.hex_20.hex_d2.Thm_RobustOpt2009_RobustMDP_RobustDP_entropy_weak_duality

theorem solution {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (v : Fin n → ℝ) (ρ β₁ : ℝ) (hρ : 0 < ρ) (hβ₁ : 0 ≤ β₁)
    (hreach : ρ ≤ ∑ j, (q j * Real.exp (β₁ * v j) / ∑ k, q k * Real.exp (β₁ * v k)) *
      Real.log ((q j * Real.exp (β₁ * v j) / ∑ k, q k * Real.exp (β₁ * v k)) / q j)) :
    ∃ η > 0,
      IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * v j) ''
          {p | p ∈ stdSimplex ℝ (Fin n) ∧ ∑ j, p j * Real.log (p j / q j) ≤ ρ})
        (η * ρ + η * Real.log (∑ j, q j * Real.exp (v j / η))) ∧
      ∀ η' > 0, η * ρ + η * Real.log (∑ j, q j * Real.exp (v j / η)) ≤
        η' * ρ + η' * Real.log (∑ j, q j * Real.exp (v j / η')) := by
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
  have hρmem : ρ ∈ Set.Icc (g 0) (g β₁) := ⟨by rw [hg0]; exact hρ.le, hreach⟩
  obtain ⟨β, hβ, hgβ⟩ := intermediate_value_Icc hβ₁ hgc.continuousOn hρmem
  have hpos : 0 < β := by
    rcases eq_or_lt_of_le hβ.1 with h0 | h
    · rw [← h0, hg0] at hgβ; linarith
    · exact h
  have hη : 0 < 1 / β := one_div_pos.mpr hpos
  have hrw : ∀ j, v j / (1 / β) = β * v j := fun j => by field_simp
  have ht := RobustOpt2009.RobustMDP.RobustDP.entropy_tilted_optimal q hq hqpos v (1 / β) ρ hη
    (by simp only [hrw]; exact hgβ)
  refine ⟨1 / β, hη, ht, fun η' hη' => ?_⟩
  obtain ⟨p, hp, hpv⟩ := ht.1
  rw [← hpv]
  exact RobustOpt2009.RobustMDP.RobustDP.entropy_weak_duality q hq hqpos ρ η' hη' v p hp
