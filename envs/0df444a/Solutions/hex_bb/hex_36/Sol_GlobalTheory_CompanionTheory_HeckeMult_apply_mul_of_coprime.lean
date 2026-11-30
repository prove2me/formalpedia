-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckeMult.apply_mul_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:02:20.44661+00:00
-- url     : https://prove2.me/submissions/672de94f-0506-402b-98ac-639f994c0165

import Mathlib
import Definitions.hex_5b.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ApplyMulOfCoprime
import Theorems.hex_ed.hex_44.Thm_GlobalTheory_CompanionTheory_HeckeMult_apply_prime_pow_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeMult
variable {R : Type*} [CommRing R]
namespace GlobalTheory.CompanionTheory.HeckeMult
theorem _root_.solution (a c : ℕ → R) (h1 : a 1 = 1)
    (hcop : ∀ p, p.Prime → ∀ n, 0 < n → ¬ p ∣ n → a (p * n) = a p * a n)
    (hrec : ∀ p, p.Prime → ∀ n, 0 < n → a (p * (p * n)) = a p * a (p * n) - c p * a n)
    (m n : ℕ) (hmn : Nat.Coprime m n) : a (m * n) = a m * a n := by
  induction m using Nat.recOnPosPrimePosCoprime generalizing n with
  | prime_pow p k hp hk =>
    have hpn : ¬ p ∣ n := fun h =>
      hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes (Nat.Coprime.coprime_dvd_left (dvd_pow_self p hk.ne') hmn) dvd_rfl h)
    have hn : 0 < n := Nat.pos_of_ne_zero fun h => hpn (h ▸ dvd_zero p)
    exact apply_prime_pow_mul a c h1 hcop hrec hp hn hpn k
  | zero =>
    have : n = 1 := by simpa using hmn
    subst this
    simp [h1]
  | one => simp [h1]
  | coprime x y _ _ hxy ihx ihy =>
    have hx : Nat.Coprime x n := Nat.Coprime.coprime_dvd_left (dvd_mul_right x y) hmn
    have hy : Nat.Coprime y n := Nat.Coprime.coprime_dvd_left (dvd_mul_left y x) hmn
    rw [mul_assoc, ihx _ (Nat.Coprime.mul_right hxy hx), ihy _ hy, ihx _ hxy, mul_assoc]
end GlobalTheory.CompanionTheory.HeckeMult
