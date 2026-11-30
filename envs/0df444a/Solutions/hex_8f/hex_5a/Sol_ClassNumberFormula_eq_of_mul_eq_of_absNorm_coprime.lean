-- Prove2me | solution 1 for ClassNumberFormula.eq_of_mul_eq_of_absNorm_coprime
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T13:56:35.009198+00:00
-- url     : https://prove2.me/submissions/91442327-9f74-4e3d-b90a-e24453cc1bcb

import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker

set_option autoImplicit false

open NumberField UniqueFactorizationMonoid

/-- Uniqueness of the coprime-norm factorization of an ideal. -/
theorem solution (K : Type*) [Field K] [NumberField K]
    {m n : ℕ} (hmn : Nat.Coprime m n)
    (I₁ J₁ I₂ J₂ : Ideal (𝓞 K))
    (hI₁ : Ideal.absNorm I₁ = m) (hJ₁ : Ideal.absNorm J₁ = n)
    (hI₂ : Ideal.absNorm I₂ = m) (hJ₂ : Ideal.absNorm J₂ = n)
    (h : I₁ * J₁ = I₂ * J₂) :
    I₁ = I₂ ∧ J₁ = J₂ := by
  -- Ideals of norms `m` and `n` share no common prime factors when `gcd(m,n)=1`.
  have no_common_I₁_J₂ : ∀ ⦃d : Ideal (𝓞 K)⦄, d ∣ I₁ → d ∣ J₂ → ¬Prime d := by
    intro d hdI hdJ hPd
    have hd_le_I : I₁ ≤ d := Ideal.dvd_iff_le.mp hdI
    have hd_le_J : J₂ ≤ d := Ideal.dvd_iff_le.mp hdJ
    have hNd_m : Ideal.absNorm d ∣ m := by
      rw [← hI₁]
      exact Ideal.absNorm_dvd_absNorm_of_le hd_le_I
    have hNd_n : Ideal.absNorm d ∣ n := by
      rw [← hJ₂]
      exact Ideal.absNorm_dvd_absNorm_of_le hd_le_J
    have hNd1 : Ideal.absNorm d = 1 :=
      Nat.eq_one_of_dvd_coprimes hmn hNd_m hNd_n
    have : d = ⊤ := (Ideal.absNorm_eq_one_iff).mp hNd1
    exact hPd.not_isUnit (Ideal.isUnit_iff.mpr this)
  have no_common_I₂_J₁ : ∀ ⦃d : Ideal (𝓞 K)⦄, d ∣ I₂ → d ∣ J₁ → ¬Prime d := by
    intro d hdI hdJ hPd
    have hd_le_I : I₂ ≤ d := Ideal.dvd_iff_le.mp hdI
    have hd_le_J : J₁ ≤ d := Ideal.dvd_iff_le.mp hdJ
    have hNd_m : Ideal.absNorm d ∣ m := by
      rw [← hI₂]
      exact Ideal.absNorm_dvd_absNorm_of_le hd_le_I
    have hNd_n : Ideal.absNorm d ∣ n := by
      rw [← hJ₁]
      exact Ideal.absNorm_dvd_absNorm_of_le hd_le_J
    have hNd1 : Ideal.absNorm d = 1 :=
      Nat.eq_one_of_dvd_coprimes hmn hNd_m hNd_n
    have : d = ⊤ := (Ideal.absNorm_eq_one_iff).mp hNd1
    exact hPd.not_isUnit (Ideal.isUnit_iff.mpr this)
  -- Case `m = 0`: then `n = 1` by coprimality, so `Iᵢ = ⊥` and `Jᵢ = ⊤`.
  by_cases hm0 : m = 0
  · have hn1 : n = 1 := (Nat.coprime_zero_left n).mp (by simpa [hm0] using hmn)
    have hI₁bot : I₁ = ⊥ := Ideal.absNorm_eq_zero_iff.mp (hI₁.trans hm0)
    have hI₂bot : I₂ = ⊥ := Ideal.absNorm_eq_zero_iff.mp (hI₂.trans hm0)
    have hJ₁top : J₁ = ⊤ := (Ideal.absNorm_eq_one_iff).mp (hJ₁.trans hn1)
    have hJ₂top : J₂ = ⊤ := (Ideal.absNorm_eq_one_iff).mp (hJ₂.trans hn1)
    exact ⟨hI₁bot.trans hI₂bot.symm, hJ₁top.trans hJ₂top.symm⟩
  -- Now `m ≠ 0`, so `I₁ ≠ ⊥`.
  have hI₁ne : I₁ ≠ ⊥ := mt Ideal.absNorm_eq_zero_iff.mpr (by rw [hI₁]; exact hm0)
  have hI₂ne : I₂ ≠ ⊥ := mt Ideal.absNorm_eq_zero_iff.mpr (by rw [hI₂]; exact hm0)
  -- Euclid: `I₁ ∣ I₂ J₂` and no common primes with `J₂` ⇒ `I₁ ∣ I₂`.
  have hI₁dvd : I₁ ∣ I₂ :=
    dvd_of_dvd_mul_left_of_no_prime_factors hI₁ne no_common_I₁_J₂ (h ▸ dvd_mul_right I₁ J₁)
  have hI₂dvd : I₂ ∣ I₁ :=
    dvd_of_dvd_mul_left_of_no_prime_factors hI₂ne no_common_I₂_J₁
      (h.symm ▸ dvd_mul_right I₂ J₂)
  have hIeq : I₁ = I₂ := associated_iff_eq.mp (associated_of_dvd_dvd hI₁dvd hI₂dvd)
  -- Cancel `I₁` on the left.
  have hJeq : J₁ = J₂ := by
    have : I₁ * J₁ = I₁ * J₂ := by simpa [hIeq] using h
    exact mul_left_cancel₀ hI₁ne this
  exact ⟨hIeq, hJeq⟩
