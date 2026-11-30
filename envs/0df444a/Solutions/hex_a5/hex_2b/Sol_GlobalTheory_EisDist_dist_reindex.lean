-- Prove2me | solution 1 for GlobalTheory.EisDist.dist_reindex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:56:45.78942+00:00
-- url     : https://prove2.me/submissions/4a8468e5-a251-4991-89ac-9b0f3e34d598

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_cf.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisFDistribution

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.EisDist
namespace GlobalTheory.EisDist
theorem _root_.solution (p M j : ℕ) (hp : 0 < p) {K : Type} [Field K] [CharZero K] (ζ : K) (hM : 0 < M)
    (hj : 1 ≤ j) (a₁ a₂ : ℤ) (n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, (if (p : ℤ) ∣ (d : ℤ) then (p : K) *
      ((if ((n / d : ℕ) : ℤ) ≡ a₁ [ZMOD M] then (((n / d : ℕ) : K) / ((p * M : ℕ) : K)) ^ (j - 1) * ζ ^ (a₂ * d) else 0) -
       (if -((n / d : ℕ) : ℤ) ≡ a₁ [ZMOD M] then (-(((n / d : ℕ) : K) / ((p * M : ℕ) : K))) ^ (j - 1) * ζ ^ (-(a₂ * d)) else 0))
      else 0) =
    (p : K) ^ ((2 : ℤ) - j) * (if p ∣ n then coefPos j M (ζ ^ p) a₁ a₂ (n / p) else 0) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hpK : (p : K) ≠ 0 := by exact_mod_cast hp.ne'
  have hMK : (M : K) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [Nat.add_sub_cancel]
  have hz : (p : K) ^ ((2 : ℤ) - ((j' + 1 : ℕ) : ℤ)) = p / p ^ j' := by
    rw [show (2 : ℤ) - ((j' + 1 : ℕ) : ℤ) = 1 - (j' : ℤ) by push_cast; ring, zpow_sub₀ hpK, zpow_one,
      zpow_natCast]
  rw [hz]
  by_cases hpn : p ∣ n
  · rw [if_pos hpn]
    obtain ⟨m, rfl⟩ := hpn
    have hm : m ≠ 0 := by
      rintro rfl
      simp at hn
    rw [Nat.mul_div_cancel_left m hp]
    simp only [coefPos, Nat.add_sub_cancel]
    rw [← Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_nbij' (fun d => d / p) (fun e => p * e)
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors, Int.natCast_dvd_natCast] at hd
      obtain ⟨⟨hdn, -⟩, e, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left e hp]
      simp only [Nat.mem_divisors]
      exact ⟨Nat.dvd_of_mul_dvd_mul_left hp hdn, hm⟩
    · intro e he
      simp only [Nat.mem_divisors] at he
      simp only [Finset.mem_filter, Nat.mem_divisors, Int.natCast_dvd_natCast]
      exact ⟨⟨mul_dvd_mul_left p he.1, Nat.mul_ne_zero hp.ne' hm⟩, dvd_mul_right p e⟩
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors, Int.natCast_dvd_natCast] at hd
      exact Nat.mul_div_cancel' hd.2
    · intro e _
      exact Nat.mul_div_cancel_left e hp
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors, Int.natCast_dvd_natCast] at hd
      obtain ⟨-, e, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left e hp, Nat.mul_div_mul_left m e hp]
      have hz1 : ζ ^ (a₂ * ((p * e : ℕ) : ℤ)) = (ζ ^ p) ^ (a₂ * e) := by
        rw [← zpow_natCast ζ p, ← zpow_mul]
        congr 1
        push_cast
        ring
      have hz2 : ζ ^ (-(a₂ * ((p * e : ℕ) : ℤ))) = (ζ ^ p) ^ (-(a₂ * e)) := by
        rw [← zpow_natCast ζ p, ← zpow_mul]
        congr 1
        push_cast
        ring
      have hq1 : ∀ x : K, (x / ((p * M : ℕ) : K)) ^ j' = (x / M) ^ j' / p ^ j' := fun x => by
        push_cast
        rw [mul_comm (p : K) M, ← div_div, div_pow]
      have hq2 : ∀ x : K, (-(x / ((p * M : ℕ) : K))) ^ j' = (-(x / M)) ^ j' / p ^ j' := fun x => by
        push_cast
        rw [mul_comm (p : K) M, ← div_div, ← neg_div, div_pow]
      rw [hz1, hz2]
      simp only [hq1, hq2]
      split_ifs <;> ring
  · rw [if_neg hpn, mul_zero]
    apply Finset.sum_eq_zero
    intro d hd
    rw [if_neg]
    intro hd'
    apply hpn
    have : p ∣ d := by exact_mod_cast hd'
    exact this.trans (Nat.dvd_of_mem_divisors hd)
end GlobalTheory.EisDist
