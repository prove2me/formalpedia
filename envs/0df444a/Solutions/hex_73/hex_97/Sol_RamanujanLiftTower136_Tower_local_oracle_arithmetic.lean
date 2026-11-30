-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.local_oracle_arithmetic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:07:23.702565+00:00
-- url     : https://prove2.me/submissions/971ebf68-0ecd-4515-adf3-43ab19d2c5bd

import Mathlib

namespace RLT136HS

/-- Hensel step for a monic quadratic with odd linear coefficient: exactly one of `x`, `x + 2^s`
is a root modulo `2^(s+1)`. -/
theorem hensel_step (b c x : ℤ) (s : ℕ) (hs : 1 ≤ s) (hb : Odd b)
    (hx : (2 : ℤ) ^ s ∣ x ^ 2 + b * x + c) :
    (2 : ℤ) ^ (s + 1) ∣ x ^ 2 + b * x + c ↔
      ¬ (2 : ℤ) ^ (s + 1) ∣ (x + 2 ^ s) ^ 2 + b * (x + 2 ^ s) + c := by
  obtain ⟨q, hq⟩ := hx
  obtain ⟨k, hk⟩ := hb
  obtain ⟨t, ht⟩ : ∃ t : ℕ, s = t + 1 := ⟨s - 1, by omega⟩
  have h2 : (2 : ℤ) ^ s = 2 * 2 ^ t := by rw [ht, pow_succ]; ring
  have hpos : (2 : ℤ) ^ s ≠ 0 := by positivity
  have e1 : (x + 2 ^ s) ^ 2 + b * (x + 2 ^ s) + c = 2 ^ s * (q + 2 * x + b + 2 ^ s) := by
    linear_combination hq
  rw [e1, hq, pow_succ, mul_dvd_mul_iff_left hpos, mul_dvd_mul_iff_left hpos, hk, h2]
  constructor
  · rintro ⟨m, hm⟩ ⟨m', hm'⟩; omega
  · intro h
    by_contra h'
    apply h
    rcases Int.emod_two_eq_zero_or_one q with h3 | h3
    · exact absurd (Int.dvd_of_emod_eq_zero h3) h'
    · exact ⟨(q + 1) / 2 + x + k + 2 ^ t, by omega⟩

theorem lift_bit (u n : ℕ) :
    (u % 2 ^ (n + 1) - u % 2 ^ n) / 2 ^ n = u / 2 ^ n % 2 ∧ u / 2 ^ n % 2 < 2 := by
  refine ⟨?_, Nat.mod_lt _ (by norm_num)⟩
  rw [Nat.mod_pow_succ, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by positivity)]

theorem odd_unit (k : ℕ) (e : ℤ) (he : Odd e) : IsUnit (e : ZMod (2 ^ k)) := by
  obtain ⟨m, rfl⟩ := he
  have hn : IsNilpotent ((2 * m : ℤ) : ZMod (2 ^ k)) := by
    refine ⟨k, ?_⟩
    push_cast
    rw [mul_pow]
    have : ((2 : ZMod (2 ^ k))) ^ k = 0 := by
      have := ZMod.natCast_self (2 ^ k)
      push_cast at this
      exact this
    rw [this, zero_mul]
  have := hn.isUnit_one_add
  push_cast at this ⊢
  rwa [add_comm] at this

end RLT136HS

theorem solution :
    (∀ (b c x : ℤ) (s : ℕ), 1 ≤ s → Odd b → (2 : ℤ) ^ s ∣ x ^ 2 + b * x + c →
      ((2 : ℤ) ^ (s + 1) ∣ x ^ 2 + b * x + c ↔
        ¬ (2 : ℤ) ^ (s + 1) ∣ (x + 2 ^ s) ^ 2 + b * (x + 2 ^ s) + c)) ∧
    (∀ u n : ℕ, (u % 2 ^ (n + 1) - u % 2 ^ n) / 2 ^ n = u / 2 ^ n % 2 ∧ u / 2 ^ n % 2 < 2) ∧
    (∀ (k : ℕ) (e : ℤ), Odd e → IsUnit (e : ZMod (2 ^ k))) :=
  ⟨fun b c x s hs hb hx => RLT136HS.hensel_step b c x s hs hb hx, RLT136HS.lift_bit,
    RLT136HS.odd_unit⟩
