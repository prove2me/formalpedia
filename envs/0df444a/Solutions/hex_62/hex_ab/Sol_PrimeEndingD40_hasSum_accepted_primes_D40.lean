-- Prove2me | solution 1 for PrimeEndingD40.hasSum_accepted_primes_D40
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T12:27:33.417641+00:00
-- url     : https://prove2.me/submissions/ed9eda00-bee8-4558-a9b9-2ce73e4317e6

import Mathlib


/-!
# Corrected D40, in its coprime-to-30 von Mangoldt form

This file is new work for the prime-endings route. It stays in the
absolute-convergence half-plane `1 < s.re`; no continuation or zero-free assertion
is made.
-/

open Complex DirichletCharacter ArithmeticFunction Topology

namespace CorrectedD40

/-- The prime factors occurring in the wheel modulus. -/
theorem primeFactors_thirty : (30 : ℕ).primeFactors = {2, 3, 5} := by
  rw [show (30 : ℕ) = 2 * (3 * 5) by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num),
    Nat.Prime.primeFactors (by norm_num)]
  rfl

/-- The principal (imprimitive) character modulo 30 is precisely the coprimality
indicator. -/
theorem one_char30_apply (n : ℕ) :
    (1 : DirichletCharacter ℂ 30) n = if n.Coprime 30 then 1 else 0 := by
  split_ifs with h
  · exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n 30).mpr h)
  · exact MulCharClass.map_nonunit _
      (fun hu => h ((ZMod.isUnit_iff_coprime n 30).mp hu))

/-- The three removed Euler factors, with their product kept in a fixed order. -/
noncomputable def euler30 (s : ℂ) : ℂ :=
  (1 - (2 : ℂ) ^ (-s)) * (1 - (3 : ℂ) ^ (-s)) *
    (1 - (5 : ℂ) ^ (-s)) * riemannZeta s

/-- The Dirichlet series of the coprime-to-30 indicator is zeta with precisely
its 2, 3 and 5 Euler factors removed. -/
theorem coprime30_series {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun (n : ℕ) => if n.Coprime 30 then (1 : ℂ) else 0) s = euler30 s := by
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  rw [LSeries_congr (fun {n} _ => (one_char30_apply n).symm) s,
    ← LFunction_eq_LSeries _ hs, ← LFunctionTrivChar,
    LFunctionTrivChar_eq_mul_riemannZeta hs1, primeFactors_thirty]
  simp [euler30, Finset.prod_insert, mul_assoc]

/-- Exact logarithmic-derivative form of corrected D40. -/
theorem coprime30_vonMangoldt_logDeriv {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun (n : ℕ) => if n.Coprime 30 then (Λ n : ℂ) else 0) s =
      -deriv euler30 s / euler30 s := by
  have h := LSeries_twist_vonMangoldt_eq
    (1 : DirichletCharacter ℂ 30) hs
  have hcongr :
      LSeries (fun (n : ℕ) => if n.Coprime 30 then (Λ n : ℂ) else 0) s =
        LSeries ((fun (n : ℕ) => (1 : DirichletCharacter ℂ 30) n) * (fun (n : ℕ) => (Λ n : ℂ))) s := by
    apply LSeries_congr
    intro n hn
    simp [one_char30_apply]
  rw [hcongr, h]
  have hfun : (fun z : ℂ => LSeries (fun (n : ℕ) => (1 : DirichletCharacter ℂ 30) n) z) =ᶠ[𝓝 s]
      fun z => LSeries (fun (n : ℕ) => if n.Coprime 30 then (1 : ℂ) else 0) z := by
    filter_upwards with z
    exact LSeries_congr (fun {n} _ => one_char30_apply n) z
  have hderiv : deriv (LSeries (fun (n : ℕ) => (1 : DirichletCharacter ℂ 30) n)) s =
      deriv euler30 s := by
    rw [hfun.deriv_eq]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz
    exact coprime30_series hz
  have hvalue : LSeries (fun (n : ℕ) => (1 : DirichletCharacter ℂ 30) n) s = euler30 s := by
    rw [LSeries_congr (fun {n} _ => one_char30_apply n) s]
    exact coprime30_series hs
  rw [hderiv, hvalue]

/-- Nonvanishing of an Euler factor in the absolute-convergence half-plane. -/
theorem one_sub_natCast_cpow_neg_ne_zero {p : ℕ} (hp : p.Prime) {s : ℂ}
    (hs : 1 < s.re) : 1 - (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have hnorm := norm_prime_cpow_le_one_half ⟨p, hp⟩ hs
  have hq : (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h).symm
  rw [hq, norm_one] at hnorm
  norm_num at hnorm

/-- The derivative of `1 - p^(-z)` at `s`. -/
theorem hasDerivAt_one_sub_natCast_cpow_neg (p : ℕ) (hp : p.Prime) (s : ℂ) :
    HasDerivAt (fun z : ℂ => 1 - (p : ℂ) ^ (-z))
      ((p : ℂ) ^ (-s) * Complex.log p) s := by
  have h := ((hasDerivAt_neg' s).const_cpow
    (c := (p : ℂ)) (Or.inl (by exact_mod_cast hp.ne_zero))).const_sub 1
  simpa only [neg_neg, mul_neg, mul_one] using h

/-- Rewriting a correction denominator using negative rather than positive
complex powers.  All denominator nonvanishing is explicit. -/
theorem correction_eq {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 < s.re) :
    (Real.log p : ℂ) / ((p : ℂ) ^ s - 1) =
      (p : ℂ) ^ (-s) * Complex.log p / (1 - (p : ℂ) ^ (-s)) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hx : (p : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hp0)
  have hq : (p : ℂ) ^ (-s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hp0)
  have hA := one_sub_natCast_cpow_neg_ne_zero hp hs
  rw [Complex.ofReal_log (Nat.cast_nonneg p)]
  simp only [ofReal_natCast]
  rw [show (p : ℂ) ^ (-s) = ((p : ℂ) ^ s)⁻¹ from Complex.cpow_neg _ _]
  have hx1 : (p : ℂ) ^ s ≠ 1 := by
    intro h
    apply hA
    rw [Complex.cpow_neg, h, inv_one, sub_self]
  field_simp

/-- **Corrected D40.**  The coprime-to-30 restriction removes all three Euler
factors at 2, 3 and 5, and no others. -/
theorem D40 {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun (n : ℕ) => if n.Coprime 30 then (Λ n : ℂ) else 0) s =
      -deriv riemannZeta s / riemannZeta s -
        ((Real.log 2 : ℂ) / ((2 : ℂ) ^ s - 1) +
         (Real.log 3 : ℂ) / ((3 : ℂ) ^ s - 1) +
         (Real.log 5 : ℂ) / ((5 : ℂ) ^ s - 1)) := by
  rw [coprime30_vonMangoldt_logDeriv hs]
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have h2 := hasDerivAt_one_sub_natCast_cpow_neg 2 Nat.prime_two s
  have h3 := hasDerivAt_one_sub_natCast_cpow_neg 3 (by norm_num) s
  have h5 := hasDerivAt_one_sub_natCast_cpow_neg 5 (by norm_num) s
  have hz := (differentiableAt_riemannZeta hs1).hasDerivAt
  have hprod := ((h2.fun_mul h3).fun_mul h5).fun_mul hz
  have hd : deriv euler30 s =
      (((((2 : ℂ) ^ (-s) * Complex.log 2) * (1 - (3 : ℂ) ^ (-s)) +
          (1 - (2 : ℂ) ^ (-s)) * ((3 : ℂ) ^ (-s) * Complex.log 3)) *
            (1 - (5 : ℂ) ^ (-s)) +
          (1 - (2 : ℂ) ^ (-s)) * (1 - (3 : ℂ) ^ (-s)) *
            ((5 : ℂ) ^ (-s) * Complex.log 5)) * riemannZeta s +
        (1 - (2 : ℂ) ^ (-s)) * (1 - (3 : ℂ) ^ (-s)) *
          (1 - (5 : ℂ) ^ (-s)) * deriv riemannZeta s) := by
    change deriv (fun z : ℂ =>
      (1 - (2 : ℂ) ^ (-z)) * (1 - (3 : ℂ) ^ (-z)) *
        (1 - (5 : ℂ) ^ (-z)) * riemannZeta z) s = _
    simpa only [Nat.cast_ofNat] using hprod.deriv
  have hc2 : (Real.log 2 : ℂ) / ((2 : ℂ) ^ s - 1) =
      (2 : ℂ) ^ (-s) * Complex.log 2 / (1 - (2 : ℂ) ^ (-s)) := by
    simpa only [Nat.cast_ofNat] using correction_eq Nat.prime_two hs
  have hc3 : (Real.log 3 : ℂ) / ((3 : ℂ) ^ s - 1) =
      (3 : ℂ) ^ (-s) * Complex.log 3 / (1 - (3 : ℂ) ^ (-s)) := by
    simpa only [Nat.cast_ofNat] using correction_eq (by norm_num : Nat.Prime 3) hs
  have hc5 : (Real.log 5 : ℂ) / ((5 : ℂ) ^ s - 1) =
      (5 : ℂ) ^ (-s) * Complex.log 5 / (1 - (5 : ℂ) ^ (-s)) := by
    simpa only [Nat.cast_ofNat] using correction_eq (by norm_num : Nat.Prime 5) hs
  rw [hd, hc2, hc3, hc5]
  have hn2 := one_sub_natCast_cpow_neg_ne_zero Nat.prime_two hs
  have hn3 := one_sub_natCast_cpow_neg_ne_zero (by norm_num : Nat.Prime 3) hs
  have hn5 := one_sub_natCast_cpow_neg_ne_zero (by norm_num : Nat.Prime 5) hs
  have hn0 := riemannZeta_ne_zero_of_one_lt_re hs
  norm_num only [Nat.cast_ofNat] at hn2 hn3 hn5
  simp only [euler30]
  field_simp [hn2, hn3, hn5, hn0]
  ring

end CorrectedD40

#check @CorrectedD40.D40
#print axioms CorrectedD40.primeFactors_thirty
#print axioms CorrectedD40.one_char30_apply
#print axioms CorrectedD40.coprime30_series
#print axioms CorrectedD40.coprime30_vonMangoldt_logDeriv
#print axioms CorrectedD40.one_sub_natCast_cpow_neg_ne_zero
#print axioms CorrectedD40.hasDerivAt_one_sub_natCast_cpow_neg
#print axioms CorrectedD40.correction_eq
#print axioms CorrectedD40.D40

/-!
# Prime-local Lambert series and the coprime-to-30 von Mangoldt series

This file is independent of `riemannZeta` and its derivative. It proves a
prime-power reindexing directly from `LSeriesSummable` and Mathlib's
prime-power equivalence.
-/

open Complex ArithmeticFunction DirichletCharacter

namespace PrimeLocal

/-- The von Mangoldt coefficients whose indices are coprime to `30`. -/
noncomputable def coprime30Lambda (n : ℕ) : ℂ :=
  if n.Coprime 30 then (Λ n : ℂ) else 0

/-- One term of the Lambert series at a prime, including the coprimality test. -/
noncomputable def acceptedLocalTerm (p : Nat.Primes) (s : ℂ) : ℂ :=
  if (p : ℕ).Coprime 30 then (p : ℂ).log / ((p : ℂ) ^ s - 1) else 0

lemma one_char_apply (N n : ℕ) :
    (1 : DirichletCharacter ℂ N) n = if n.Coprime N then 1 else 0 := by
  split_ifs with h
  · exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).mpr h)
  · exact MulCharClass.map_nonunit _ (fun hu => h ((ZMod.isUnit_iff_coprime n N).mp hu))

lemma coprime30Lambda_zero : coprime30Lambda 0 = 0 := by
  simp [coprime30Lambda, Nat.Coprime]

/-- L-series summability for the restricted coefficients, with no separate
convergence hypothesis hidden in the statement. -/
lemma summable_coprime30Lambda {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable coprime30Lambda s := by
  rw [LSeriesSummable_congr s (fun {n} _ => ?_)]
  · exact LSeriesSummable_twist_vonMangoldt (1 : DirichletCharacter ℂ 30) hs
  · simp [one_char_apply, coprime30Lambda]

lemma support_coprime30Lambda_term (s : ℂ) :
    Function.support (LSeries.term coprime30Lambda s) ⊆ {n | IsPrimePow n} := by
  intro n hn
  rw [Function.mem_support, LSeries.term_def] at hn
  by_contra hnp
  apply hn
  have hn0 : n ≠ 0 := by
    intro hn0
    subst n
    exact hn (by simp)
  rw [if_neg hn0]
  have hz : (Λ n : ℝ) = 0 := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp
  have hzC : (Λ n : ℂ) = 0 := by exact_mod_cast hz
  simp [coprime30Lambda, hzC]

/-- The local geometric ratio has norm below one throughout the right half-plane. -/
lemma norm_prime_neg_cpow_lt_one (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_natCast_cpow_of_pos (mod_cast p.prop.pos), neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (mod_cast p.prop.one_lt) (by linarith)

/-- Absolute convergence of the local prime-power expansion for `Re s > 0`. -/
lemma summable_prime_powers (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun k : ℕ => (p : ℂ).log * (((p : ℂ) ^ (-s)) ^ (k + 1))) := by
  have hx := norm_prime_neg_cpow_lt_one p hs
  have hg := (summable_geometric_of_norm_lt_one hx).mul_left
    ((p : ℂ).log * (p : ℂ) ^ (-s))
  simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hg

/-- The closed prime-local Lambert factor, valid for every `Re s > 0`. -/
theorem prime_local_expansion (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) :
    (∑' k : ℕ, (p : ℂ).log * (((p : ℂ) ^ (-s)) ^ (k + 1))) =
      (p : ℂ).log / ((p : ℂ) ^ s - 1) := by
  have hx := norm_prime_neg_cpow_lt_one p hs
  have hg : (∑' k : ℕ, ((p : ℂ) ^ (-s)) ^ (k + 1)) =
      (p : ℂ) ^ (-s) * (1 - (p : ℂ) ^ (-s))⁻¹ := by
    calc
      _ = (p : ℂ) ^ (-s) * ∑' k : ℕ, ((p : ℂ) ^ (-s)) ^ k := by
        simpa only [pow_succ'] using (tsum_mul_left (a := (p : ℂ) ^ (-s))
          (f := fun k : ℕ => ((p : ℂ) ^ (-s)) ^ k))
      _ = _ := by rw [tsum_geometric_of_norm_lt_one hx]
  rw [show (∑' k : ℕ, (p : ℂ).log * (((p : ℂ) ^ (-s)) ^ (k + 1))) =
      (p : ℂ).log * ∑' k : ℕ, (((p : ℂ) ^ (-s)) ^ (k + 1)) by
        exact (tsum_mul_left (a := (p : ℂ).log)
          (f := fun k : ℕ => ((p : ℂ) ^ (-s)) ^ (k + 1)))]
  rw [hg, Complex.cpow_neg]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast p.prop.pos.ne'
  have hne : (p : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hp)
  field_simp [hp, hne]

/-- The local prime-power series has the stated Lambert factor as its sum. -/
theorem hasSum_prime_powers (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun k : ℕ => (p : ℂ).log * (((p : ℂ) ^ (-s)) ^ (k + 1)))
      ((p : ℂ).log / ((p : ℂ) ^ s - 1)) := by
  rw [← prime_local_expansion p hs]
  exact (summable_prime_powers p hs).hasSum

/-- Evaluation of one restricted L-series term on a positive prime power. -/
lemma coprime30Lambda_primePow (p : Nat.Primes) (k : ℕ) (s : ℂ) :
    LSeries.term coprime30Lambda s (p ^ (k + 1)) =
      if (p : ℕ).Coprime 30 then
        (p : ℂ).log * (((p : ℂ) ^ (-s)) ^ (k + 1)) else 0 := by
  have hne : (p : ℕ) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) p.prop.ne_zero
  rw [LSeries.term_def, if_neg hne]
  by_cases hcop : (p : ℕ).Coprime 30
  · have hp' : (p ^ (k + 1) : ℕ).Coprime 30 := Nat.Coprime.pow_left _ hcop
    rw [coprime30Lambda, if_pos hp', if_pos hcop]
    rw [vonMangoldt_apply_pow (Nat.succ_ne_zero k), vonMangoldt_apply_prime p.prop]
    rw [Complex.ofReal_log (Nat.cast_nonneg (p : ℕ))]
    have hpow : (((p : ℂ) ^ (k + 1)) ^ s) = ((p : ℂ) ^ s) ^ (k + 1) :=
      (natCast_cpow_natCast_mul (p : ℕ) (k + 1) s).symm.trans
        (Complex.cpow_nat_mul (p : ℂ) (k + 1) s)
    rw [div_eq_mul_inv, Nat.cast_pow, hpow, ← inv_pow, ← Complex.cpow_neg]
    simp only [ofReal_natCast]
  · have hp' : ¬ (p ^ (k + 1) : ℕ).Coprime 30 := by
      intro h
      exact hcop ((Nat.coprime_pow_left_iff (Nat.succ_pos k) _ _).mp h)
    simp [coprime30Lambda, hp', hcop]

/-- The corrected coprime-to-30 von Mangoldt L-series is exactly the sum of
accepted-prime Lambert factors. The proof uses absolute convergence and the
canonical equivalence between prime powers and `(p,k)` with exponent `k+1`. -/
theorem coprime30_LSeries_eq_prime_local {s : ℂ} (hs : 1 < s.re) :
    LSeries coprime30Lambda s = ∑' p : Nat.Primes, acceptedLocalTerm p s := by
  rw [LSeries]
  rw [tsum_eq_tsum_primes_of_support_subset_prime_powers
    (summable_coprime30Lambda hs) (support_coprime30Lambda_term s)]
  apply tsum_congr
  intro p
  rw [show (∑' k : ℕ, LSeries.term coprime30Lambda s (p ^ (k + 1))) =
      ∑' k : ℕ, if (p : ℕ).Coprime 30 then
        (p : ℂ).log * (((p : ℂ) ^ (-s)) ^ (k + 1)) else 0 by
    apply tsum_congr
    intro k
    exact coprime30Lambda_primePow p k s]
  by_cases hcop : (p : ℕ).Coprime 30
  · simp only [acceptedLocalTerm, if_pos hcop]
    exact prime_local_expansion p (by linarith)
  · simp [acceptedLocalTerm, hcop]

/-- The accepted prime-local terms are summable, not merely equal as
possibly-nonconvergent `tsum` expressions. -/
theorem summable_acceptedLocalTerm {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes => acceptedLocalTerm p s) := by
  have hf : Summable (LSeries.term coprime30Lambda s) := summable_coprime30Lambda hs
  have hsub : Summable (fun n : {n : ℕ // IsPrimePow n} =>
      LSeries.term coprime30Lambda s n) := hf.subtype _
  have hpair₀ : Summable ((fun n : {n : ℕ // IsPrimePow n} =>
      LSeries.term coprime30Lambda s n) ∘ Nat.Primes.prodNatEquiv) :=
    Nat.Primes.prodNatEquiv.summable_iff.mpr hsub
  have hpair : Summable (fun pk : Nat.Primes × ℕ =>
      LSeries.term coprime30Lambda s (pk.1 ^ (pk.2 + 1))) := by
    have heq : ((fun n : {n : ℕ // IsPrimePow n} =>
        LSeries.term coprime30Lambda s n) ∘ Nat.Primes.prodNatEquiv) =
        (fun pk : Nat.Primes × ℕ =>
          LSeries.term coprime30Lambda s (pk.1 ^ (pk.2 + 1))) := by
      funext pk
      rcases pk with ⟨p, k⟩
      simp only [Function.comp_def, Nat.Primes.prodNatEquiv_apply]
    rw [← heq]
    exact hpair₀
  apply hpair.prod.congr
  intro p
  rw [show (∑' k : ℕ, LSeries.term coprime30Lambda s (p ^ (k + 1))) =
      ∑' k : ℕ, if (p : ℕ).Coprime 30 then
        (p : ℂ).log * (((p : ℂ) ^ (-s)) ^ (k + 1)) else 0 by
    apply tsum_congr
    intro k
    exact coprime30Lambda_primePow p k s]
  by_cases hcop : (p : ℕ).Coprime 30
  · simp only [acceptedLocalTerm, if_pos hcop]
    exact prime_local_expansion p (by linarith)
  · simp [acceptedLocalTerm, hcop]

/-- A prime is coprime to `30` exactly when it is larger than `5`. -/
lemma prime_coprime30_iff (p : ℕ) (hp : p.Prime) : p.Coprime 30 ↔ 5 < p := by
  constructor
  · intro hc
    by_contra h
    have hle : p ≤ 5 := Nat.le_of_not_gt h
    have hp2 : 2 ≤ p := hp.two_le
    have hp5 : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
    rcases hp5 with rfl | rfl | rfl | rfl
    · norm_num [Nat.Coprime] at hc
    · norm_num [Nat.Coprime] at hc
    · norm_num at hp
    · norm_num [Nat.Coprime] at hc
  · intro h5
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have hd' : p ∣ 2 * (3 * 5) := by
      simpa only [show 2 * (3 * 5) = 30 by norm_num] using hd
    rcases hp.dvd_mul.mp hd' with h2 | h35
    · have heq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h2
      omega
    · rcases hp.dvd_mul.mp h35 with h3 | h5'
      · have heq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h3
        omega
      · have heq : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5'
        omega

/-- The same identity with the actual accepted-prime condition `5 < p`. -/
theorem coprime30_LSeries_eq_accepted_primes {s : ℂ} (hs : 1 < s.re) :
    LSeries coprime30Lambda s =
      ∑' p : Nat.Primes, if 5 < (p : ℕ) then
        (p : ℂ).log / ((p : ℂ) ^ s - 1) else 0 := by
  rw [coprime30_LSeries_eq_prime_local hs]
  apply tsum_congr
  intro p
  simp only [acceptedLocalTerm, prime_coprime30_iff (p : ℕ) p.prop]

/-- Absolute summability in the elementary real-norm formulation. -/
theorem summable_norm_accepted_primes {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes => ‖if 5 < (p : ℕ) then
      (p : ℂ).log / ((p : ℂ) ^ s - 1) else 0‖) := by
  apply (summable_acceptedLocalTerm hs).norm.congr
  intro p
  simp only [acceptedLocalTerm, prime_coprime30_iff (p : ℕ) p.prop]

/-- The prime-base expansion with the actual accepted-prime predicate, oriented
from the prime sum to the restricted von Mangoldt L-series. -/
theorem accepted_primes_eq_coprime30_LSeries {s : ℂ} (hs : 1 < s.re) :
    (∑' p : Nat.Primes, if 5 < (p : ℕ) then
      (p : ℂ).log / ((p : ℂ) ^ s - 1) else 0) = LSeries coprime30Lambda s :=
  (coprime30_LSeries_eq_accepted_primes hs).symm

/-- Fully unfolded version of the corrected coefficient function. -/
theorem accepted_primes_eq_corrected_LSeries {s : ℂ} (hs : 1 < s.re) :
    (∑' p : Nat.Primes, if 5 < (p : ℕ) then
      (p : ℂ).log / ((p : ℂ) ^ s - 1) else 0) =
      LSeries (fun n => if n.Coprime 30 then (Λ n : ℂ) else 0) s := by
  change (∑' p : Nat.Primes, if 5 < (p : ℕ) then
    (p : ℂ).log / ((p : ℂ) ^ s - 1) else 0) = LSeries coprime30Lambda s
  exact accepted_primes_eq_coprime30_LSeries hs

example (s : ℂ) : acceptedLocalTerm ⟨2, by norm_num⟩ s = 0 := by
  norm_num [acceptedLocalTerm, Nat.Coprime]
example (s : ℂ) : acceptedLocalTerm ⟨3, by norm_num⟩ s = 0 := by
  norm_num [acceptedLocalTerm, Nat.Coprime]
example (s : ℂ) : acceptedLocalTerm ⟨5, by norm_num⟩ s = 0 := by
  norm_num [acceptedLocalTerm, Nat.Coprime]

/-- The explicit accepted-prime family is summable. -/
theorem summable_accepted_primes {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes => if 5 < (p : ℕ) then
      (p : ℂ).log / ((p : ℂ) ^ s - 1) else 0) :=
  summable_norm_iff.mp (summable_norm_accepted_primes hs)

/-- The accepted primes feed a genuinely convergent generating function whose
sum is the corrected coprime-to-30 von Mangoldt L-series. -/
theorem hasSum_accepted_primes {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p : Nat.Primes => if 5 < (p : ℕ) then
      (p : ℂ).log / ((p : ℂ) ^ s - 1) else 0)
      (LSeries (fun n => if n.Coprime 30 then (Λ n : ℂ) else 0) s) := by
  rw [← accepted_primes_eq_corrected_LSeries hs]
  exact (summable_accepted_primes hs).hasSum

#check accepted_primes_eq_corrected_LSeries
#print axioms PrimeLocal.summable_prime_powers
#print axioms PrimeLocal.hasSum_prime_powers
#print axioms PrimeLocal.summable_acceptedLocalTerm
#print axioms PrimeLocal.summable_norm_accepted_primes
#print axioms PrimeLocal.accepted_primes_eq_corrected_LSeries
#print axioms PrimeLocal.hasSum_accepted_primes
#check PrimeLocal.prime_local_expansion
#check PrimeLocal.hasSum_prime_powers
#check PrimeLocal.summable_norm_accepted_primes
#check PrimeLocal.hasSum_accepted_primes
#check coprime30_LSeries_eq_accepted_primes
#print axioms PrimeLocal.prime_local_expansion
#print axioms PrimeLocal.coprime30_LSeries_eq_accepted_primes

end PrimeLocal

/-!
# The accepted-prime Lambert series to corrected D40

Both ingredients are proved in this package, for `1 < s.re`.
This is an exact generating-function identity, not a zero-free statement or an
argument principle.  No conjecture about RH or GRH is asserted.
-/

namespace PrimeEndingD40

/-- The actual accepted primes generate the corrected zeta logarithmic
derivative with all three local corrections, in their convergence half-plane. -/
theorem accepted_primes_D40 {s : ℂ} (hs : 1 < s.re) :
    (∑' p : Nat.Primes, if 5 < (p : ℕ) then
      (p : ℂ).log / ((p : ℂ) ^ s - 1) else 0) =
      -deriv riemannZeta s / riemannZeta s -
        ((Real.log 2 : ℂ) / ((2 : ℂ) ^ s - 1) +
         (Real.log 3 : ℂ) / ((3 : ℂ) ^ s - 1) +
         (Real.log 5 : ℂ) / ((5 : ℂ) ^ s - 1)) := by
  exact (PrimeLocal.accepted_primes_eq_corrected_LSeries hs).trans
    (CorrectedD40.D40 hs)

/-- Convergence is explicitly witnessed by `HasSum`; this is not merely a
value assigned by `tsum` or a partial-sum heuristic. -/
theorem hasSum_accepted_primes_D40 {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p : Nat.Primes => if 5 < (p : ℕ) then
      (p : ℂ).log / ((p : ℂ) ^ s - 1) else 0)
      (-deriv riemannZeta s / riemannZeta s -
        ((Real.log 2 : ℂ) / ((2 : ℂ) ^ s - 1) +
         (Real.log 3 : ℂ) / ((3 : ℂ) ^ s - 1) +
         (Real.log 5 : ℂ) / ((5 : ℂ) ^ s - 1))) := by
  rw [← CorrectedD40.D40 hs]
  exact PrimeLocal.hasSum_accepted_primes hs

#print axioms PrimeEndingD40.accepted_primes_D40
#print axioms PrimeEndingD40.hasSum_accepted_primes_D40

end PrimeEndingD40

theorem solution {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p : Nat.Primes => if 5 < (p : ℕ) then
      (p : ℂ).log / ((p : ℂ) ^ s - 1) else 0)
      (-deriv riemannZeta s / riemannZeta s -
        ((Real.log 2 : ℂ) / ((2 : ℂ) ^ s - 1) +
         (Real.log 3 : ℂ) / ((3 : ℂ) ^ s - 1) +
         (Real.log 5 : ℂ) / ((5 : ℂ) ^ s - 1))) := by
  exact PrimeEndingD40.hasSum_accepted_primes_D40 hs
