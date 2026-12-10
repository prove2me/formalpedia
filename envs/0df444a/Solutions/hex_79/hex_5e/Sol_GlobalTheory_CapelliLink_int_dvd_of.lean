-- Prove2me | solution 1 for GlobalTheory.CapelliLink.int_dvd_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T10:08:55.971484+00:00
-- url     : https://prove2.me/submissions/0a383b0b-f645-481a-95f5-64b91312d243

import Mathlib
set_option autoImplicit false
theorem solution {O : Type} [CommRing O] {ϖ : O} (hϖ : ¬ IsUnit ϖ) {l : ℕ} (hl : l.Prime)
    (hϖl : ϖ ∣ (l : O)) (d : ℤ) (hd : ϖ ∣ (d : O)) : (l : ℤ) ∣ d := by
  by_contra hnd
  have hcop : IsCoprime (l : ℤ) d := by
    rw [Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hl)]; exact hnd
  obtain ⟨a, b, hab⟩ := hcop
  have h1 : ϖ ∣ (1 : O) := by
    have : (1 : O) = (a : O) * (l : O) + (b : O) * (d : O) := by exact_mod_cast congrArg (Int.cast : ℤ → O) hab.symm
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right hϖl _) (dvd_mul_of_dvd_right hd _)
  exact hϖ (isUnit_of_dvd_one h1)
