-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.split_primes_extension
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:04:48.875134+00:00
-- url     : https://prove2.me/submissions/94b3b709-f04a-41bd-bca8-269e427cf3d2

import Mathlib

namespace RLT136XP

theorem two_roots_qr (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp17 : p ≠ 17)
    (hsqp : IsSquare ((p : ℕ) : ZMod 17)) :
    ∃ s t : ZMod p, s ≠ t ∧ s ^ 2 - s - 4 = 0 ∧ t ^ 2 - t - 4 = 0 := by
  have := Fact.mk hp
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have hsq : IsSquare ((17 : ℕ) : ZMod p) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 17) (q := p) (by norm_num) hp2).mp hsqp
  obtain ⟨x, hx⟩ := hsq
  push_cast at hx
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    rcases (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp this with rfl
    exact hp2 rfl
  have h17 : (17 : ZMod p) ≠ 0 := by
    intro h
    have : ((17 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    rcases (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp this with rfl
    exact hp17 rfl
  have hx0 : x ≠ 0 := by rintro rfl; apply h17; simpa using hx
  refine ⟨(1 + x) / 2, (1 - x) / 2, ?_, ?_, ?_⟩
  · intro h
    apply hx0
    have : (1 + x) = (1 - x) := by
      have := congrArg (· * 2) h; simpa [div_mul_cancel₀ _ h2] using this
    have : 2 * x = 0 := by linear_combination this
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' h2
    · exact h'
  · field_simp; linear_combination (-1) * hx
  · field_simp; linear_combination (-1) * hx

theorem examples : IsSquare ((13 : ℕ) : ZMod 17) ∧ IsSquare ((19 : ℕ) : ZMod 17) ∧
    IsSquare ((43 : ℕ) : ZMod 17) ∧ Nat.Prime 13 ∧ Nat.Prime 19 ∧ Nat.Prime 43 := by
  refine ⟨⟨8, by decide⟩, ⟨6, by decide⟩, ⟨3, by decide⟩, by norm_num, by norm_num, by norm_num⟩

theorem one_mod_is_square (p : ℕ) (hm : p % 17 = 1) : IsSquare ((p : ℕ) : ZMod 17) := by
  have : ((p : ℕ) : ZMod 17) = 1 := by rw [← ZMod.natCast_mod, hm]; simp
  rw [this]; exact ⟨1, by ring⟩

end RLT136XP

theorem solution :
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 17 → IsSquare ((p : ℕ) : ZMod 17) →
      ∃ s t : ZMod p, s ≠ t ∧ s ^ 2 - s - 4 = 0 ∧ t ^ 2 - t - 4 = 0) ∧
    (∀ p : ℕ, p % 17 = 1 → IsSquare ((p : ℕ) : ZMod 17)) ∧
    (IsSquare ((13 : ℕ) : ZMod 17) ∧ IsSquare ((19 : ℕ) : ZMod 17) ∧
      IsSquare ((43 : ℕ) : ZMod 17) ∧ Nat.Prime 13 ∧ Nat.Prime 19 ∧ Nat.Prime 43) :=
  ⟨fun p hp h2 h17 hs => RLT136XP.two_roots_qr p hp h2 h17 hs, RLT136XP.one_mod_is_square,
    RLT136XP.examples⟩
