-- Prove2me | solution 1 for ManyBodyChirality.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:10:11.380481+00:00
-- url     : https://prove2.me/submissions/49431246-5825-485f-9c94-92174302235d

import Mathlib
import Definitions.hex_aa.hex_d3.Def_ManyBodyChirality_AnyonTheory
import Theorems.hex_b6.hex_0d.Thm_ManyBodyChirality_lemma_2

open Matrix

open ManyBodyChirality

/-- Hensel step for `x ^ 2 + 1` at an odd prime `p`: a solution modulo `p ^ (j+1)` lifts to a
solution modulo `p ^ (j+2)`. -/
private lemma mbc_hensel_step (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (j : ℕ) (x : ℤ)
    (hx : (p : ℤ) ^ (j + 1) ∣ x ^ 2 + 1) : ∃ y : ℤ, (p : ℤ) ^ (j + 2) ∣ y ^ 2 + 1 := by
  obtain ⟨c, hc⟩ := hx
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpx : ¬ (p : ℤ) ∣ x := by
    intro h
    have h1 : (p : ℤ) ∣ x ^ 2 := dvd_pow h two_ne_zero
    have h2 : (p : ℤ) ∣ x ^ 2 + 1 := by
      rw [hc]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero j)) c
    have h3 : (p : ℤ) ∣ 1 := by
      have := dvd_sub h2 h1
      simpa using this
    exact hpz.not_isUnit (isUnit_of_dvd_one h3)
  have hp2' : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have : p ∣ 2 := by exact_mod_cast h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  have hndvd : ¬ (p : ℤ) ∣ 2 * x := by
    intro h
    rcases hpz.dvd_or_dvd h with h | h
    · exact hp2' h
    · exact hpx h
  have hcop : IsCoprime (p : ℤ) (2 * x) := (Prime.coprime_iff_not_dvd hpz).mpr hndvd
  obtain ⟨a, b, hab⟩ := hcop
  -- `a * p + b * (2 * x) = 1`
  refine ⟨x - c * b * (p : ℤ) ^ (j + 1), ?_⟩
  refine ⟨c * a + c ^ 2 * b ^ 2 * (p : ℤ) ^ j, ?_⟩
  linear_combination hc - (p : ℤ) ^ (j + 1) * c * hab

/-- For a prime `p ≡ 1 (mod 4)` and every exponent `e`, `-1` is a square modulo `p ^ e`. -/
private lemma mbc_isSquare_neg_one_prime_pow (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1) (e : ℕ) :
    IsSquare (-1 : ZMod (p ^ e)) := by
  have hp2 : p ≠ 2 := by
    intro h; subst h; norm_num at hp4
  cases e with
  | zero =>
    rw [pow_zero]
    exact ⟨0, Subsingleton.elim _ _⟩
  | succ j =>
    have key : ∃ x : ℤ, (p : ℤ) ^ (j + 1) ∣ x ^ 2 + 1 := by
      induction j with
      | zero =>
        have : Fact p.Prime := ⟨hp⟩
        obtain ⟨y, hy⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p % 4 ≠ 3)
        refine ⟨(ZMod.cast y : ℤ), ?_⟩
        rw [zero_add, pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        linear_combination -hy
      | succ j ih =>
        obtain ⟨x, hx⟩ := ih
        exact mbc_hensel_step p hp hp2 j x hx
    obtain ⟨x, hx⟩ := key
    refine ⟨(x : ZMod (p ^ (j + 1))), ?_⟩
    have h0 : ((x ^ 2 + 1 : ℤ) : ZMod (p ^ (j + 1))) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast hx
    push_cast at h0
    linear_combination -h0

/-- `-1` is a square modulo every finite product of prime powers `p ^ e p` with `p ≡ 1 (mod 4)`. -/
private lemma mbc_isSquare_neg_one_prod (S : Finset ℕ) (e : ℕ → ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p % 4 = 1) : IsSquare (-1 : ZMod (∏ p ∈ S, p ^ e p)) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact ⟨0, Subsingleton.elim _ _⟩
  | insert p S hpS ih =>
    rw [Finset.prod_insert hpS]
    have hp := hS p (Finset.mem_insert_self p S)
    apply ZMod.isSquare_neg_one_mul
    · apply Nat.Coprime.prod_right
      intro q hq
      have hq' := hS q (Finset.mem_insert_of_mem hq)
      apply Nat.Coprime.pow
      rw [Nat.coprime_primes hp.1 hq'.1]
      rintro rfl
      exact hpS hq
    · exact mbc_isSquare_neg_one_prime_pow p hp.1 hp.2 (e p)
    · exact ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))

private lemma mbc_not_isSquare_neg_one_four : ¬ IsSquare (-1 : ZMod 4) := by
  rintro ⟨r, hr⟩
  have : ∀ s : ZMod 4, (-1 : ZMod 4) ≠ s * s := by decide
  exact this r hr

/-- The arithmetic core of Theorem 1: `-1` is a square modulo `d ≥ 1` iff `d` is a product of
prime powers `p ^ m` with `p ≡ 1 (mod 4)`, possibly times `2`. -/
private lemma mbc_isSquare_neg_one_iff (d : ℕ) (hd : 0 < d) :
    IsSquare (-1 : ZMod d) ↔
      ∃ (S : Finset ℕ) (e : ℕ → ℕ), (∀ p ∈ S, p.Prime ∧ p % 4 = 1) ∧
        (d = ∏ p ∈ S, p ^ e p ∨ d = 2 * ∏ p ∈ S, p ^ e p) := by
  constructor
  · intro h
    refine ⟨d.primeFactors.erase 2, d.factorization, ?_, ?_⟩
    · intro p hp
      have hp' := Finset.mem_of_mem_erase hp
      have hne := Finset.ne_of_mem_erase hp
      have hprime := Nat.prime_of_mem_primeFactors hp'
      refine ⟨hprime, ?_⟩
      have h3 := Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hp' h
      have hodd : p % 2 = 1 := hprime.mod_two_eq_one_iff_ne_two.mpr hne
      omega
    · have hfac : d = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
        have := Nat.prod_factorization_pow_eq_self hd.ne'
        rw [Finsupp.prod, Nat.support_factorization] at this
        exact this.symm
      by_cases h2 : 2 ∈ d.primeFactors
      · right
        have he2 : d.factorization 2 = 1 := by
          have h1 : 0 < d.factorization 2 :=
            Nat.Prime.factorization_pos_of_dvd Nat.prime_two hd.ne'
              (Nat.dvd_of_mem_primeFactors h2)
          have h2' : d.factorization 2 < 2 := by
            by_contra hcon
            replace hcon := not_lt.mp hcon
            have h4 : 2 ^ 2 ∣ d := (Nat.prime_two.pow_dvd_iff_le_factorization hd.ne').mpr hcon
            rw [show (2 : ℕ) ^ 2 = 4 by norm_num] at h4
            exact mbc_not_isSquare_neg_one_four (ZMod.isSquare_neg_one_of_dvd h4 h)
          omega
        rw [← Finset.mul_prod_erase _ _ h2, he2, pow_one] at hfac
        exact hfac
      · left
        rw [Finset.erase_eq_of_notMem h2]
        exact hfac
  · rintro ⟨S, e, hS, hd' | hd'⟩
    · rw [hd']
      exact mbc_isSquare_neg_one_prod S e hS
    · rw [hd']
      apply ZMod.isSquare_neg_one_mul
      · apply Nat.Coprime.prod_right
        intro q hq
        apply Nat.Coprime.pow_right
        have hq' := hS q hq
        rw [Nat.coprime_primes Nat.prime_two hq'.1]
        rintro rfl
        norm_num at hq'
      · exact ⟨1, by decide⟩
      · exact mbc_isSquare_neg_one_prod S e hS

/-- **Theorem 1 (Mirror invariance)** (arXiv:2606.20472v1, p. 20, eq. (51)). For `d ≥ 1` and `k`
coprime to `d`, `A_d^{(k)} ≃ A_d^{(-k)}` if and only if `d = ∏_j p_j^{m_j}` or `d = 2 ∏_j p_j^{m_j}`
with every `p_j` an odd prime, `p_j ≡ 1 (mod 4)` (empty products allowed). -/
theorem solution (d : ℕ) (hd : 0 < d) (k : ℤ) (hk : Int.gcd k d = 1) :
    (Zkd d k).Iso (Zkd d (-k)) ↔
      ∃ (S : Finset ℕ) (e : ℕ → ℕ), (∀ p ∈ S, p.Prime ∧ p % 4 = 1) ∧
        (d = ∏ p ∈ S, p ^ e p ∨ d = 2 * ∏ p ∈ S, p ^ e p) := by
  rw [lemma_2 d hd k]
  have hg : Nat.gcd d k.natAbs = 1 := by
    rw [Nat.gcd_comm]
    rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast] at hk
    exact hk
  rw [hg, Nat.div_one, ← mbc_isSquare_neg_one_iff d hd]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, by rw [← hx]; ring⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, by rw [hx]; ring⟩
