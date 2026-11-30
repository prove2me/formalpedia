-- Prove2me | solution 1 for LehmerTotient.counterexample_constraints
-- status  : ACCEPTED   (prove)
-- author  : @DLamdata
-- created : 2026-11-28T15:19:44.916424+00:00
-- url     : https://prove2.me/submissions/e13a9940-4f61-4103-acbe-927f2786f086

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped BigOperators

theorem solution {n : Nat} (hn : 1 < n)
    (hcomp : ¬ Nat.Prime n) (h : Nat.totient n ∣ n - 1) :
    Odd n ∧ Squarefree n ∧ 7 ≤ (Nat.primeFactors n).card := by
  have hnpos : 0 < n := by omega
  have hn2 : 2 < n := by
    have : n ≠ 2 := fun he => hcomp (he ▸ Nat.prime_two)
    omega
  have hodd : Odd n := by
    have he := (Nat.totient_even hn2).two_dvd.trans h
    rw [Nat.odd_iff]
    omega
  have noCommon {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : ¬ p ∣ n.totient := by
    intro hpd
    have hdiff := Nat.dvd_sub hd (hpd.trans h)
    rw [show n - (n - 1) = 1 by omega] at hdiff
    exact hp.not_dvd_one hdiff
  have hsq : Squarefree n := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hpp
    have hφ := Nat.totient_dvd_of_dvd hpp
    rw [Nat.totient_mul_of_prime_of_dvd hp (dvd_refl p)] at hφ
    exact noCommon hp ((dvd_mul_right p p).trans hpp) ((dvd_mul_right p _).trans hφ)
  refine ⟨hodd, hsq, ?_⟩
  by_contra! hlt
  have hcard : n.primeFactors.card ≤ 6 := by omega
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  have hphi : n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, hprod, Nat.div_self hnpos, one_mul]
  have hno2 : 2 ∉ n.primeFactors := by
    intro hp
    have := Nat.dvd_of_mem_primeFactors hp
    have := Nat.odd_iff.mp hodd
    omega

  -- The integer quotient lies strictly below the Euler product for n/φ(n).
  let R (p : ℕ) : ℚ := (p : ℚ) / ((p - 1 : ℕ) : ℚ)
  have ratio : (∏ p ∈ n.primeFactors, R p) = (n : ℚ) / n.totient := by
    have hnum : (∏ p ∈ n.primeFactors, (p : ℚ)) = (n : ℚ) :=
      (Nat.cast_prod (R := ℚ) (fun p : ℕ => p) n.primeFactors).symm.trans
        (congrArg (fun m : ℕ => (m : ℚ)) hprod)
    simp only [R, Finset.prod_div_distrib, hnum, ← Nat.cast_prod, ← hphi]
  obtain ⟨k, hk⟩ := h
  have hk2 : 2 ≤ k := by
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp at hk
      omega
    have hk1 : k ≠ 1 := by
      rintro rfl
      exact hcomp ((Nat.totient_eq_iff_prime hnpos).mp (by simpa using hk.symm))
    omega
  have hklt : (k : ℚ) < ∏ p ∈ n.primeFactors, R p := by
    rw [ratio]
    have hpos : (0 : ℚ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hnpos
    apply (lt_div_iff₀ hpos).mpr
    exact_mod_cast (show k * n.totient < n by rw [Nat.mul_comm, ← hk]; omega)

  -- With at most six prime factors other than 2 and 3 the product is < 2.
  -- At p ≥ 17 the ratio is at most 17/16. Each smaller prime occurs at most once.
  let small : Finset ℕ := {5, 7, 11, 13}
  let excess (p : ℕ) : ℚ := R p / (17 / 16)
  have excessNonneg (p : ℕ) : 0 ≤ excess p := by
    exact div_nonneg (div_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg (p - 1))) (by norm_num : (0 : ℚ) ≤ 17 / 16)
  have excessLarge (p : ℕ) (hp : 17 ≤ p) : excess p ≤ 1 := by
    have hpq : (17 : ℚ) ≤ p := by exact_mod_cast hp
    dsimp [excess, R]
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    apply (div_le_iff₀ (by norm_num : (0 : ℚ) < 17 / 16)).mpr
    rw [one_mul]
    apply (div_le_iff₀ (by linarith : (0 : ℚ) < (p : ℚ) - 1)).mpr
    linarith
  have excessSmall (p : ℕ) (hp : p ∈ small) : 1 ≤ excess p := by
    simp only [small, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num [excess, R]
  have smallPrimes : ∀ p : Fin 17, p.val.Prime → p.val ≠ 2 → p.val ≠ 3 →
      p.val ∈ small := by decide
  have bound (s : Finset ℕ) (hs : s ⊆ n.primeFactors) (h3 : 3 ∉ s)
      (hc : s.card ≤ 6) : (∏ p ∈ s, R p) < 2 := by
    have comp : (∏ p ∈ s, excess p) ≤ ∏ p ∈ small, excess p := by
      calc
        _ ≤ ∏ p ∈ s ∩ small, excess p := by
          apply Finset.prod_le_prod_of_subset_of_le_one Finset.inter_subset_left
            (fun p _ => excessNonneg p)
          intro p hp hout
          apply excessLarge
          by_contra! hshort
          have hp2 : p ≠ 2 := fun he => hno2 (he ▸ hs hp)
          have hp3 : p ≠ 3 := fun he => h3 (he ▸ hp)
          exact hout (Finset.mem_inter.mpr ⟨hp, smallPrimes ⟨p, hshort⟩
            (Nat.prime_of_mem_primeFactors (hs hp)) hp2 hp3⟩)
        _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
          (fun p _ => excessNonneg p) (fun p hp _ => excessSmall p hp)
    have normalized : (∏ p ∈ s, R p) / (17 / 16 : ℚ) ^ s.card ≤
        ∏ p ∈ small, excess p := by
      simpa only [excess, Finset.prod_div_distrib, Finset.prod_const, div_pow] using comp
    calc
      _ ≤ (∏ p ∈ small, excess p) * (17 / 16 : ℚ) ^ s.card :=
        (div_le_iff₀ (by positivity)).mp normalized
      _ ≤ (∏ p ∈ small, excess p) * (17 / 16 : ℚ) ^ 6 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hc)
          (Finset.prod_nonneg (fun p _ => excessNonneg p))
      _ < 2 := by norm_num [small, excess, R, Finset.prod_insert]

  by_cases h3 : 3 ∈ n.primeFactors
  · have hrest := bound (n.primeFactors.erase 3) (Finset.erase_subset _ _)
        (Finset.notMem_erase _ _) (Finset.card_erase_le.trans hcard)
    have hupper : (∏ p ∈ n.primeFactors, R p) < 3 := by
      rw [← Finset.mul_prod_erase _ R h3, show R 3 = 3 / 2 by norm_num [R]]
      linarith
    have hklt3 : k < 3 := by exact_mod_cast hklt.trans hupper
    have hkeq : k = 2 := by omega

    -- Modulo three, every remaining prime contributes a factor 1 to the totient.
    have hd3 := Nat.dvd_of_mem_primeFactors h3
    have hnot := noCommon Nat.prime_three hd3
    have hmod (p : ℕ) (hp : p ∈ n.primeFactors.erase 3) : (p - 1) % 3 = 1 := by
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
      have pp := Nat.prime_of_mem_primeFactors hmem
      have hd := Nat.dvd_of_mem_primeFactors hmem
      have hpred : p - 1 ∣ n.totient := by
        simpa only [Nat.totient_prime pp] using Nat.totient_dvd_of_dvd hd
      have hne0 : ¬ 3 ∣ p := fun hdvd =>
        hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp hdvd).symm
      have hne1 : ¬ 3 ∣ p - 1 := fun hdvd => hnot (hdvd.trans hpred)
      omega
    have hrestMod : (∏ p ∈ n.primeFactors.erase 3, (p - 1)) % 3 = 1 := by
      rw [Finset.prod_nat_mod, Finset.prod_congr rfl hmod, Finset.prod_const_one]
      decide
    have hphiMod : n.totient % 3 = 2 := by
      rw [hphi, ← Finset.mul_prod_erase _ (fun p : ℕ => p - 1) h3, Nat.mul_mod, hrestMod]
    rw [hkeq] at hk
    omega
  · have hsmall := bound n.primeFactors (fun _ hp => hp) h3 hcard
    have hklt2 : k < 2 := by exact_mod_cast hklt.trans hsmall
    omega
