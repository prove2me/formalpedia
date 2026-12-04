-- Prove2me | solution 1 for HoltzRH.fourth_power_hypothesis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-04T13:09:35.864459+00:00
-- url     : https://prove2.me/submissions/20520899-8e0c-42ec-88bf-d0abbd973e85

import Definitions.hex_bb.hex_cc.Def_HoltzRH
import Theorems.hex_87.hex_ce.Thm_GRHLean_eventually_primeError_le_rpow

open Finset Filter

namespace HoltzRH

lemma admissible_parameters (d : Nat.Primes) (hd : (d : ℕ) % Q = 9239) :
    18480 ∣ 2 * ((d : ℕ) + 1) ∧ ¬ 18480 ∣ (d : ℕ) + 1 := by
  unfold Q at hd; omega

/-- The pointwise bound `R_d(x) ≤ x^{8ε₀ - 1/2}` for large `x`, from the platform. -/
lemma eventually_R_le (d : Nat.Primes) (hd : (d : ℕ) % Q = 9239) {ε₀ : ℝ} (h₀ : 0 < ε₀)
    (h₁ : ε₀ < 1 / 100) : ∀ᶠ x in atTop, R d x ≤ x ^ (8 * ε₀ + 2⁻¹ - 1) := by
  let P : GRHLean.Parameters := ⟨18480, d, dvd_refl _, d.2, admissible_parameters d hd⟩
  exact GRHLean.eventually_primeError_le_rpow P ⟨by positivity, h₁⟩

theorem fourth_power_hypothesis' : FourthPowerHypothesis := by
  intro ε hε d hd
  set ε₀ : ℝ := min (ε / 64) (1 / 200) with hε₀
  have h0 : 0 < ε₀ := lt_min (by positivity) (by norm_num)
  have h1 : ε₀ < 1 / 100 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have h2 : 32 * ε₀ ≤ ε := by have := min_le_left (ε / 64) (1 / 200); linarith
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 (eventually_R_le d hd h0 h1)
  set J₀ : ℕ := ⌈X₀⌉₊
  set K : ℝ := ∑ j ∈ Icc 1 J₀, 4 * (j : ℝ) ^ 3 * |R d ((j : ℝ) ^ 4)|
  have hK : 0 ≤ K := sum_nonneg fun j _ => by positivity
  refine ⟨K + 4, fun T hT => ?_⟩
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hpow1 : (1 : ℝ) ≤ T ^ (2 + ε) := Real.one_le_rpow hT1 (by linarith)
  -- pointwise bound on each summand
  have key : ∀ j ∈ Icc 1 ⌊T⌋₊, 4 * (j : ℝ) ^ 3 * R d ((j : ℝ) ^ 4) ≤
      (if j ≤ J₀ then 4 * (j : ℝ) ^ 3 * |R d ((j : ℝ) ^ 4)| else 0) + 4 * T ^ (1 + ε) := by
    intro j hj
    obtain ⟨hj1, hjT⟩ := mem_Icc.1 hj
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hjT' : (j : ℝ) ≤ T := (Nat.le_floor_iff hT0.le).1 hjT
    have hTpos : 0 ≤ 4 * T ^ (1 + ε) := by positivity
    split_ifs with hJ
    · have := le_abs_self (R d ((j : ℝ) ^ 4))
      have : 4 * (j : ℝ) ^ 3 * R d ((j : ℝ) ^ 4) ≤ 4 * (j : ℝ) ^ 3 * |R d ((j : ℝ) ^ 4)| :=
        mul_le_mul_of_nonneg_left this (by positivity)
      linarith
    · push Not at hJ
      have hjX : X₀ ≤ (j : ℝ) ^ 4 := by
        have : X₀ ≤ (j : ℝ) := (Nat.ceil_le).1 hJ.le |>.trans le_rfl
        calc X₀ ≤ (j : ℝ) := this
          _ = (j : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (j : ℝ) ^ 4 := pow_le_pow_right₀ hj1' (by norm_num)
      have hR := hX₀ _ hjX
      have hjpos : (0 : ℝ) < j := by linarith
      have hrw : ((j : ℝ) ^ 4) ^ (8 * ε₀ + 2⁻¹ - 1) = (j : ℝ) ^ (32 * ε₀ - 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hjpos.le]; congr 1; push_cast; ring
      have hcomb : 4 * (j : ℝ) ^ 3 * (j : ℝ) ^ (32 * ε₀ - 2) = 4 * (j : ℝ) ^ (1 + 32 * ε₀) := by
        rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hjpos]; congr 2; push_cast; ring
      calc 4 * (j : ℝ) ^ 3 * R d ((j : ℝ) ^ 4)
          ≤ 4 * (j : ℝ) ^ 3 * (j : ℝ) ^ (32 * ε₀ - 2) := by
            rw [← hrw]; exact mul_le_mul_of_nonneg_left hR (by positivity)
        _ = 4 * (j : ℝ) ^ (1 + 32 * ε₀) := hcomb
        _ ≤ 4 * T ^ (1 + 32 * ε₀) := by
            gcongr
        _ ≤ 4 * T ^ (1 + ε) := by
            gcongr
        _ = 0 + 4 * T ^ (1 + ε) := by ring
  -- sum the pointwise bounds
  have hsum1 : ∑ j ∈ Icc 1 ⌊T⌋₊, (if j ≤ J₀ then 4 * (j : ℝ) ^ 3 * |R d ((j : ℝ) ^ 4)| else 0)
      ≤ K := by
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [mem_filter, mem_Icc] at hj ⊢
      omega
    · intro j _ _; positivity
  have hsum2 : ∑ _j ∈ Icc 1 ⌊T⌋₊, 4 * T ^ (1 + ε) ≤ 4 * T ^ (2 + ε) := by
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
    have : ((⌊T⌋₊ + 1 - 1 : ℕ) : ℝ) ≤ T := by
      simp only [Nat.add_sub_cancel]; exact Nat.floor_le hT0.le
    have h2e : T ^ (2 + ε) = T * T ^ (1 + ε) := by
      rw [show (2 + ε) = 1 + (1 + ε) by ring, Real.rpow_add hT0, Real.rpow_one]
    rw [h2e]
    have : 0 ≤ 4 * T ^ (1 + ε) := by positivity
    nlinarith
  calc fourthPowerSum d T
      ≤ ∑ j ∈ Icc 1 ⌊T⌋₊, ((if j ≤ J₀ then 4 * (j : ℝ) ^ 3 * |R d ((j : ℝ) ^ 4)| else 0)
          + 4 * T ^ (1 + ε)) := sum_le_sum key
    _ = _ + _ := sum_add_distrib
    _ ≤ K + 4 * T ^ (2 + ε) := add_le_add hsum1 hsum2
    _ ≤ K * T ^ (2 + ε) + 4 * T ^ (2 + ε) := by nlinarith
    _ = (K + 4) * T ^ (2 + ε) := by ring

end HoltzRH

theorem solution : HoltzRH.FourthPowerHypothesis := HoltzRH.fourth_power_hypothesis'
