-- Prove2me | solution 1 for ClassNumberFormula.exists_eq_mul_of_absNorm_mul_coprime
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T13:56:34.109084+00:00
-- url     : https://prove2.me/submissions/39bbe304-5884-49cd-9797-aa22d29ff862

import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker

set_option autoImplicit false

open NumberField UniqueFactorizationMonoid Multiset

/-- Factor an ideal of norm `mn` into ideals of norms `m` and `n` when `gcd(m,n)=1`. -/
theorem solution (K : Type*) [Field K] [NumberField K]
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hmn : Nat.Coprime m n)
    (K₀ : Ideal (𝓞 K)) (hK : Ideal.absNorm K₀ = m * n) :
    ∃ I J : Ideal (𝓞 K), I * J = K₀ ∧ Ideal.absNorm I = m ∧ Ideal.absNorm J = n := by
  classical
  have hK₀ : K₀ ≠ ⊥ := by
    intro h
    rw [h, Ideal.absNorm_bot] at hK
    exact hm ((Nat.mul_eq_zero.mp hK.symm).resolve_right hn)
  -- Split the UFD prime factorization of `K₀` by whether `N(P)` is coprime to `n`.
  let factors := normalizedFactors K₀
  let Im : Ideal (𝓞 K) := (factors.filter fun P => Nat.Coprime (Ideal.absNorm P) n).prod
  let In : Ideal (𝓞 K) := (factors.filter fun P => ¬ Nat.Coprime (Ideal.absNorm P) n).prod
  have hprod : Im * In = K₀ := by
    calc
      Im * In =
          (factors.filter (fun P => Nat.Coprime (Ideal.absNorm P) n) +
            factors.filter (fun P => ¬ Nat.Coprime (Ideal.absNorm P) n)).prod := by
          simp [Im, In, Multiset.prod_add]
      _ = factors.prod := by rw [filter_add_not]
      _ = K₀ := Ideal.prod_normalizedFactors_eq_self hK₀
  have hNmul : Ideal.absNorm Im * Ideal.absNorm In = m * n := by
    rw [← map_mul Ideal.absNorm, hprod, hK]
  -- `N(Im)` is a product of factors each coprime to `n`.
  have hIm_cop : Nat.Coprime (Ideal.absNorm Im) n := by
    refine Multiset.prod_induction (fun a : Ideal (𝓞 K) => Nat.Coprime (Ideal.absNorm a) n)
      (factors.filter fun P => Nat.Coprime (Ideal.absNorm P) n)
      (fun a b ha hb => by simpa [map_mul] using Nat.Coprime.mul_left ha hb)
      (by simp [Ideal.absNorm_top]) fun P hP => (mem_filter.mp hP).2
  -- Each factor in the `n`-part has absNorm `p^k` with `p | n`, hence is coprime to `m`.
  have hIn_cop : Nat.Coprime (Ideal.absNorm In) m := by
    refine Multiset.prod_induction (fun a : Ideal (𝓞 K) => Nat.Coprime (Ideal.absNorm a) m)
      (factors.filter fun P => ¬ Nat.Coprime (Ideal.absNorm P) n)
      (fun a b ha hb => by simpa [map_mul] using Nat.Coprime.mul_left ha hb)
      (by simp [Ideal.absNorm_top]) ?_
    intro P hP
    have hPfac : P ∈ factors := (mem_filter.mp hP).1
    have hnot : ¬ Nat.Coprime (Ideal.absNorm P) n := (mem_filter.mp hP).2
    have hPprime : Prime P := prime_of_normalized_factor _ hPfac
    have hPne : P ≠ ⊥ := hPprime.ne_zero
    have : P.IsMaximal := Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hPprime) hPne
    obtain ⟨p, k, hk, _, hp, habs⟩ := Ideal.exists_prime_and_absNorm_eq_pow (S := 𝓞 K) P
    have hg_ne : Nat.gcd (p ^ k) n ≠ 1 := by
      simpa [habs, Nat.coprime_iff_gcd_eq_one] using hnot
    have hg_pos : 0 < Nat.gcd (p ^ k) n :=
      Nat.gcd_pos_of_pos_left _ (pow_pos (Nat.Prime.pos hp) _)
    have hg_gt : 1 < Nat.gcd (p ^ k) n := lt_of_le_of_ne hg_pos hg_ne.symm
    obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hg_gt)
    have hq_dvd_pow : q ∣ p ^ k := hqg.trans (Nat.gcd_dvd_left _ _)
    have hq_eq_p : q = p :=
      (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hq_dvd_pow)
    have hp_dvd_n : p ∣ n := by
      simpa [hq_eq_p] using hqg.trans (Nat.gcd_dvd_right (p ^ k) n)
    have : Nat.Coprime (p ^ k) m := by
      rw [Nat.coprime_pow_left_iff hk]
      refine (Nat.Prime.coprime_iff_not_dvd hp).2 ?_
      intro hpm
      exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpm hp_dvd_n hmn
    simpa [habs] using this
  have hIm_dvd : Ideal.absNorm Im ∣ m := by
    have : Ideal.absNorm Im ∣ m * n := ⟨Ideal.absNorm In, hNmul.symm⟩
    exact (hIm_cop.dvd_mul_right).mp this
  have hIn_dvd : Ideal.absNorm In ∣ n := by
    have : Ideal.absNorm In ∣ m * n := ⟨Ideal.absNorm Im, by rw [← hNmul, mul_comm]⟩
    exact (hIn_cop.dvd_mul_left).mp this
  obtain ⟨t, ht⟩ := hIm_dvd
  have hIm_ne : Ideal.absNorm Im ≠ 0 := ne_zero_of_dvd_ne_zero hm ⟨t, ht⟩
  have hIn_eq_t : Ideal.absNorm In = t * n := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hIm_ne)
    calc
      Ideal.absNorm Im * Ideal.absNorm In = m * n := hNmul
      _ = (Ideal.absNorm Im * t) * n := by rw [← ht]
      _ = Ideal.absNorm Im * (t * n) := by ring
  have ht1 : t = 1 := by
    have : t * n ∣ n := by simpa [hIn_eq_t] using hIn_dvd
    have hnpos := Nat.pos_of_ne_zero hn
    have : t ∣ 1 := by
      rw [← Nat.mul_dvd_mul_iff_right hnpos, one_mul]
      exact this
    exact Nat.dvd_one.mp this
  have hIm_eq : Ideal.absNorm Im = m := by rw [ht, ht1, mul_one]
  have hIn_eq : Ideal.absNorm In = n := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hIm_ne)
    rw [hNmul, hIm_eq]
  exact ⟨Im, In, hprod, hIm_eq, hIn_eq⟩
