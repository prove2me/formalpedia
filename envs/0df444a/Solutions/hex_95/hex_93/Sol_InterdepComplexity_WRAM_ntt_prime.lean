-- Prove2me | solution 1 for InterdepComplexity.WRAM.ntt_prime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T16:47:46.1543+00:00
-- url     : https://prove2.me/submissions/0e78504f-8785-445b-bfdf-43f5d70c8862

import Mathlib
import Theorems.hex_12.hex_ce.Thm_GRH_dirichlet_zero_free_bound
import Theorems.hex_31.hex_07.Thm_GRH_grh_implies_least_prime_modEq

namespace InterdepComplexity.WRAM.NTTP

theorem _root_.solution : ∃ K : ℕ, ∀ t : ℕ, 1 ≤ t →
    ∃ p : ℕ, p.Prime ∧ 2 ^ t ∣ p - 1 ∧ p ≤ K * 4 ^ t * t ^ 2 ∧
      ∃ ω : ZMod p, orderOf ω = 2 ^ t := by
  obtain ⟨K, hK⟩ := GRH.grh_implies_least_prime_modEq
    (fun q _ χ s h1 h2 => GRH.dirichlet_zero_free_bound χ h1 h2)
  refine ⟨⌈K⌉₊ + 1, fun t ht => ?_⟩
  have hq : 2 ≤ 2 ^ t := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  obtain ⟨p, hp, hmod, hle⟩ := hK (2 ^ t) hq 1 (Nat.coprime_one_left _)
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hdvd : 2 ^ t ∣ p - 1 := by
    have := (Nat.modEq_iff_dvd' hp1).mp hmod.symm
    exact this
  refine ⟨p, hp, hdvd, ?_, ?_⟩
  · -- bound
    have hlog : Real.log ((2 ^ t : ℕ) : ℝ) ≤ t := by
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
      have : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9; linarith
      have ht0 : (0 : ℝ) ≤ t := by positivity
      nlinarith
    have hlog0 : 0 ≤ Real.log ((2 ^ t : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 ^ t by omega))
    have hK0 : 0 ≤ K := by
      by_contra hneg
      push Not at hneg
      have : K * ((2 ^ t : ℕ) : ℝ) ^ 2 * Real.log ((2 ^ t : ℕ) : ℝ) ^ 2 ≤ 0 := by
        have : 0 ≤ ((2 ^ t : ℕ) : ℝ) ^ 2 * Real.log ((2 ^ t : ℕ) : ℝ) ^ 2 := by positivity
        nlinarith
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      linarith
    have h1 : (p : ℝ) ≤ (((⌈K⌉₊ + 1) * 4 ^ t * t ^ 2 : ℕ) : ℝ) := by
      calc (p : ℝ) ≤ K * ((2 ^ t : ℕ) : ℝ) ^ 2 * Real.log ((2 ^ t : ℕ) : ℝ) ^ 2 := hle
        _ ≤ (⌈K⌉₊ + 1 : ℕ) * ((2 ^ t : ℕ) : ℝ) ^ 2 * (t : ℝ) ^ 2 := by
          have hc : K ≤ ((⌈K⌉₊ + 1 : ℕ) : ℝ) := by
            push_cast; linarith [Nat.le_ceil K]
          have hs : Real.log ((2 ^ t : ℕ) : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 := by
            exact pow_le_pow_left₀ hlog0 hlog 2
          have hA : 0 ≤ ((2 ^ t : ℕ) : ℝ) ^ 2 := by positivity
          calc K * ((2 ^ t : ℕ) : ℝ) ^ 2 * Real.log ((2 ^ t : ℕ) : ℝ) ^ 2
              ≤ ((⌈K⌉₊ + 1 : ℕ) : ℝ) * ((2 ^ t : ℕ) : ℝ) ^ 2 * Real.log ((2 ^ t : ℕ) : ℝ) ^ 2 := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                exact mul_le_mul_of_nonneg_right hc hA
            _ ≤ ((⌈K⌉₊ + 1 : ℕ) : ℝ) * ((2 ^ t : ℕ) : ℝ) ^ 2 * (t : ℝ) ^ 2 := by
                apply mul_le_mul_of_nonneg_left hs (by positivity)
        _ = (((⌈K⌉₊ + 1) * 4 ^ t * t ^ 2 : ℕ) : ℝ) := by
          push_cast; rw [← pow_mul, mul_comm t 2, pow_mul]; norm_num
    exact_mod_cast h1
  · -- element of order 2^t
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    obtain ⟨c, hc⟩ := hdvd
    have hcpos : c ≠ 0 := by
      rintro rfl
      have : p - 1 = 0 := by simpa using hc
      have := hp.two_le; omega
    refine ⟨((g ^ c : (ZMod p)ˣ) : ZMod p), ?_⟩
    rw [orderOf_units, orderOf_pow_of_dvd hcpos (by rw [hord, hc]; exact Dvd.intro_left _ rfl), hord, hc]
    exact Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hcpos)

end InterdepComplexity.WRAM.NTTP
