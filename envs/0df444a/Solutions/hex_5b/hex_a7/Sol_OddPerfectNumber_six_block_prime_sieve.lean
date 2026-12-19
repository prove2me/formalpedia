-- Prove2me | solution 1 for OddPerfectNumber.six_block_prime_sieve
-- status  : ACCEPTED   (prove)
-- author  : @frederico.cancado
-- created : 2026-12-18T16:27:27.523696+00:00
-- url     : https://prove2.me/submissions/cead9ed4-c78c-4310-ab25-e87981d0ef92

import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/- The square of each displayed product is abundant. -/
private theorem excess_3_5_7 : Nat.Abundant ((3 * 5 * 7 : ℕ) ^ 2) := by
  rw [show (3 * 5 * 7 : ℕ) ^ 2 = 3 ^ 2 * 5 ^ 2 * 7 ^ 2 by norm_num, Nat.abundant_iff_sum_divisors]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3 ^ 2 * 5 ^ 2) (7 ^ 2) by decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3 ^ 2) (5 ^ 2) by decide)]
  rw [Nat.sum_divisors_prime_pow (k := 2) (show Nat.Prime 3 by decide)]
  rw [Nat.sum_divisors_prime_pow (k := 2) (show Nat.Prime 5 by decide)]
  rw [Nat.sum_divisors_prime_pow (k := 2) (show Nat.Prime 7 by decide)]
  norm_num [Finset.sum_range_succ]

private theorem excess_9_5_11 : Nat.Abundant ((9 * 5 * 11 : ℕ) ^ 2) := by
  rw [show (9 * 5 * 11 : ℕ) ^ 2 = 3 ^ 4 * 5 ^ 2 * 11 ^ 2 by norm_num, Nat.abundant_iff_sum_divisors]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3 ^ 4 * 5 ^ 2) (11 ^ 2) by decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3 ^ 4) (5 ^ 2) by decide)]
  rw [Nat.sum_divisors_prime_pow (k := 4) (show Nat.Prime 3 by decide)]
  rw [Nat.sum_divisors_prime_pow (k := 2) (show Nat.Prime 5 by decide)]
  rw [Nat.sum_divisors_prime_pow (k := 2) (show Nat.Prime 11 by decide)]
  norm_num [Finset.sum_range_succ]

private theorem excess_9_5_13 : Nat.Abundant ((9 * 5 * 13 : ℕ) ^ 2) := by
  rw [show (9 * 5 * 13 : ℕ) ^ 2 = 3 ^ 4 * 5 ^ 2 * 13 ^ 2 by norm_num, Nat.abundant_iff_sum_divisors]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3 ^ 4 * 5 ^ 2) (13 ^ 2) by decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3 ^ 4) (5 ^ 2) by decide)]
  rw [Nat.sum_divisors_prime_pow (k := 4) (show Nat.Prime 3 by decide)]
  rw [Nat.sum_divisors_prime_pow (k := 2) (show Nat.Prime 5 by decide)]
  rw [Nat.sum_divisors_prime_pow (k := 2) (show Nat.Prime 13 by decide)]
  norm_num [Finset.sum_range_succ]

private theorem excess_3_5_13_11 : Nat.Abundant ((3 * 5 * 13 * 11 : ℕ) ^ 2) := by
  rw [show (3 * 5 * 13 * 11 : ℕ) ^ 2 = 3 ^ 2 * 5 ^ 2 * 13 ^ 2 * 11 ^ 2 by norm_num, Nat.abundant_iff_sum_divisors]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3 ^ 2 * 5 ^ 2 * 13 ^ 2) (11 ^ 2) by decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3 ^ 2 * 5 ^ 2) (13 ^ 2) by decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3 ^ 2) (5 ^ 2) by decide)]
  rw [Nat.sum_divisors_prime_pow (k := 2) (show Nat.Prime 3 by decide)]
  rw [Nat.sum_divisors_prime_pow (k := 2) (show Nat.Prime 5 by decide)]
  rw [Nat.sum_divisors_prime_pow (k := 2) (show Nat.Prime 13 by decide)]
  rw [Nat.sum_divisors_prime_pow (k := 2) (show Nat.Prime 11 by decide)]
  norm_num [Finset.sum_range_succ]

private theorem excess_3_5_13_31 : Nat.Abundant ((3 * 5 * 13 * 31 : ℕ) ^ 2) := by
  rw [show (3 * 5 * 13 * 31 : ℕ) ^ 2 = 3 ^ 2 * 5 ^ 2 * 13 ^ 2 * 31 ^ 2 by norm_num, Nat.abundant_iff_sum_divisors]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3 ^ 2 * 5 ^ 2 * 13 ^ 2) (31 ^ 2) by decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3 ^ 2 * 5 ^ 2) (13 ^ 2) by decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3 ^ 2) (5 ^ 2) by decide)]
  rw [Nat.sum_divisors_prime_pow (k := 2) (show Nat.Prime 3 by decide)]
  rw [Nat.sum_divisors_prime_pow (k := 2) (show Nat.Prime 5 by decide)]
  rw [Nat.sum_divisors_prime_pow (k := 2) (show Nat.Prime 13 by decide)]
  rw [Nat.sum_divisors_prime_pow (k := 2) (show Nat.Prime 31 by decide)]
  norm_num [Finset.sum_range_succ]

private theorem excess_3_49_11_13 : Nat.Abundant ((3 * 49 * 11 * 13 : ℕ) ^ 2) := by
  rw [show (3 * 49 * 11 * 13 : ℕ) ^ 2 = 3 ^ 2 * 7 ^ 4 * 11 ^ 2 * 13 ^ 2 by norm_num, Nat.abundant_iff_sum_divisors]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3 ^ 2 * 7 ^ 4 * 11 ^ 2) (13 ^ 2) by decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3 ^ 2 * 7 ^ 4) (11 ^ 2) by decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3 ^ 2) (7 ^ 4) by decide)]
  rw [Nat.sum_divisors_prime_pow (k := 2) (show Nat.Prime 3 by decide)]
  rw [Nat.sum_divisors_prime_pow (k := 4) (show Nat.Prime 7 by decide)]
  rw [Nat.sum_divisors_prime_pow (k := 2) (show Nat.Prime 11 by decide)]
  rw [Nat.sum_divisors_prime_pow (k := 2) (show Nat.Prime 13 by decide)]
  norm_num [Finset.sum_range_succ]

private theorem excess_3_7_11_13_19 : Nat.Abundant ((3 * 7 * 11 * 13 * 19 : ℕ) ^ 2) := by
  rw [show (3 * 7 * 11 * 13 * 19 : ℕ) ^ 2 = 3 ^ 2 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2 by norm_num, Nat.abundant_iff_sum_divisors]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3 ^ 2 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2) (19 ^ 2) by decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3 ^ 2 * 7 ^ 2 * 11 ^ 2) (13 ^ 2) by decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3 ^ 2 * 7 ^ 2) (11 ^ 2) by decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3 ^ 2) (7 ^ 2) by decide)]
  rw [Nat.sum_divisors_prime_pow (k := 2) (show Nat.Prime 3 by decide)]
  rw [Nat.sum_divisors_prime_pow (k := 2) (show Nat.Prime 7 by decide)]
  rw [Nat.sum_divisors_prime_pow (k := 2) (show Nat.Prime 11 by decide)]
  rw [Nat.sum_divisors_prime_pow (k := 2) (show Nat.Prime 13 by decide)]
  rw [Nat.sum_divisors_prime_pow (k := 2) (show Nat.Prime 19 by decide)]
  norm_num [Finset.sum_range_succ]

private theorem excess_9_7_11_19 : Nat.Abundant ((9 * 7 * 11 * 19 : ℕ) ^ 2) := by
  rw [show (9 * 7 * 11 * 19 : ℕ) ^ 2 = 3 ^ 4 * 7 ^ 2 * 11 ^ 2 * 19 ^ 2 by norm_num, Nat.abundant_iff_sum_divisors]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3 ^ 4 * 7 ^ 2 * 11 ^ 2) (19 ^ 2) by decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3 ^ 4 * 7 ^ 2) (11 ^ 2) by decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3 ^ 4) (7 ^ 2) by decide)]
  rw [Nat.sum_divisors_prime_pow (k := 4) (show Nat.Prime 3 by decide)]
  rw [Nat.sum_divisors_prime_pow (k := 2) (show Nat.Prime 7 by decide)]
  rw [Nat.sum_divisors_prime_pow (k := 2) (show Nat.Prime 11 by decide)]
  rw [Nat.sum_divisors_prime_pow (k := 2) (show Nat.Prime 19 by decide)]
  norm_num [Finset.sum_range_succ]

private theorem support_of_sigma {p m t a r : ℕ}
    (hpN : Nat.Perfect (p ^ (6*t+5) * m ^ 2)) (hr : r.Prime) (hr2 : r ≠ 2)
    (ha : (∑ d ∈ a.divisors, d) ∣ ∑ d ∈ (p ^ (6*t+5) * m ^ 2).divisors, d)
    (hdr : r ∣ ∑ d ∈ a.divisors, d) : r ∣ p * m := by
  have hd := dvd_trans hdr ha
  rw [(Nat.perfect_iff_sum_divisors_eq_two_mul hpN.2).mp hpN] at hd
  have h := (hr.dvd_mul.mp hd).resolve_left
    (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))
  exact hr.dvd_mul.mpr ((hr.dvd_mul.mp h).imp hr.dvd_of_dvd_pow hr.dvd_of_dvd_pow)

private theorem from_exact {p m t q e r : ℕ}
    (hpN : Nat.Perfect (p ^ (6*t+5) * m ^ 2)) (hc : p.Coprime m)
    (hq : q.Prime) (hd : q ^ e ∣ m) (hx : ¬ q ^ (e+1) ∣ m)
    (hr : r.Prime) (hr2 : r ≠ 2)
    (hσ : r ∣ ∑ i ∈ Finset.range (2*e+1), q ^ i) : r ∣ p*m := by
  apply support_of_sigma (a := q ^ (2*e)) hpN hr hr2
  · rw [(hc.pow (6*t+5) 2).sum_divisors_mul]
    apply dvd_mul_of_dvd_right
    obtain ⟨b, rfl⟩ := hd
    have hb : q.Coprime b := hq.coprime_iff_not_dvd.mpr fun h =>
      hx (by rw [pow_succ]; exact Nat.mul_dvd_mul_left _ h)
    have hqb : (q^e).Coprime b := hb.pow_left _
    rw [mul_pow, (hqb.pow 2 2).sum_divisors_mul]
    rw [← pow_mul, Nat.mul_comm e 2]
    apply dvd_mul_right
  · rw [Nat.sum_divisors_prime_pow hq]
    exact hσ

private theorem sigma_five_mod {p : ℕ} (hp : p.Prime) (r : ℕ) :
    (∑ d ∈ (p ^ 5).divisors, d) % r =
    (1 + p%r + (p%r)^2 + (p%r)^3 + (p%r)^4 + (p%r)^5) % r := by
  rw [Nat.sum_divisors_prime_pow hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, pow_zero, pow_one]
  have h : p ≡ p%r [MOD r] := (Nat.mod_mod p r).symm
  exact (((((Nat.ModEq.refl 1).add h).add (h.pow 2)).add (h.pow 3)).add (h.pow 4)).add (h.pow 5)

private theorem no_excess {p m t a : ℕ} (hn : Nat.Perfect (p ^ (6*t+5) * m ^ 2))
    (ha : Nat.Abundant (a^2)) (hd : a ∣ p*m) : False := by
  have hsq := pow_dvd_pow_of_dvd hd 2
  rw [mul_pow] at hsq
  have h := ha.of_dvd (hsq.trans (Nat.mul_dvd_mul (Nat.pow_dvd_pow p (by omega : 2 ≤ 6*t+5))
    (dvd_refl _))) hn.2.ne'
  exact (ne_of_lt h) hn.1.symm

private theorem pair_dvd {a b x : ℕ} (ha : a ∣ x) (hb : b ∣ x)
    (hc : Nat.Coprime a b) : a*b ∣ x := hc.mul_dvd_of_dvd_of_dvd ha hb

private theorem not_special {p q : ℕ} (hp : p.Prime) (hp4 : p%4 = 1)
    (hq : q.Prime) (h4 : q%4 ≠ 1) : ¬q ∣ p := by
  intro h
  exact h4 (((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm ▸ hp4)

private theorem six_block {p : ℕ} (hp : p.Prime) (t : ℕ) :
    (∑ d ∈ (p^5).divisors, d) ∣ ∑ d ∈ (p^(6*t+5)).divisors, d := by
  rw [Nat.sum_divisors_prime_pow hp, Nat.sum_divisors_prime_pow hp]
  change (∑ i ∈ Finset.range 6, p^i) ∣ ∑ i ∈ Finset.range (6*t+5+1), p^i
  induction t with
  | zero => exact dvd_refl _
  | succ t ih =>
    rw [show 6*(t+1)+5+1 = (6*t+5+1)+6 by omega, Finset.sum_range_add]
    apply dvd_add ih
    simp_rw [pow_add, ← Finset.mul_sum]
    apply dvd_mul_left

private theorem first_factor {p m t r : ℕ} (hn : Nat.Perfect (p^(6*t+5)*m^2))
    (hc : p.Coprime m) (hp : p.Prime) (hr : r.Prime) (hr2 : r ≠ 2)
    (h0 : ¬r ∣ p)
    (hmod : (1 + p%r + (p%r)^2 + (p%r)^3 + (p%r)^4 + (p%r)^5) % r = 0) :
    r ∣ m := by
  have hd : r ∣ ∑ d ∈ (p^5).divisors, d :=
    Nat.dvd_iff_mod_eq_zero.mpr ((sigma_five_mod hp r).trans hmod)
  have hs := support_of_sigma hn hr hr2 (a := p^5)
    (by rw [(hc.pow (6*t+5) 2).sum_divisors_mul]; exact dvd_mul_of_dvd_left (six_block hp t) _) hd
  exact (hr.dvd_mul.mp hs).resolve_left h0

private theorem five_present {p m t : ℕ} (hn : Nat.Perfect (p^(6*t+5)*m^2))
    (hc : p.Coprime m) (d3 : 3 ∣ m) (d5 : 5 ∣ m) :
    ¬11 ∣ p*m ∧
      ((¬9 ∣ m ∧ 13 ∣ p*m ∧ 125 ∣ m ∧ ¬31 ∣ p*m) ∨
       (27 ∣ m ∧ ¬13 ∣ p*m)) := by
  have u3 := dvd_mul_of_dvd_right d3 p
  have u5 := dvd_mul_of_dvd_right d5 p
  have u35 := pair_dvd u3 u5 (by decide)
  by_cases d9 : 9 ∣ m
  · have u95 := pair_dvd (dvd_mul_of_dvd_right d9 p) u5 (by decide)
    have h11 : ¬11 ∣ p*m := fun h =>
      no_excess hn excess_9_5_11 (pair_dvd u95 h (by decide))
    refine ⟨h11, Or.inr ⟨?_, fun h => no_excess hn excess_9_5_13 (pair_dvd u95 h (by decide))⟩⟩
    by_contra hx
    exact h11 (from_exact (q := 3) (e := 2) hn hc (by decide) d9 hx (by decide)
      (by decide) (by decide))
  · have u13 : 13 ∣ p*m := from_exact (q := 3) (e := 1) hn hc (by decide) d3 d9
      (by decide) (by decide) (by decide)
    have u3513 := pair_dvd u35 u13 (by decide)
    have h11 : ¬11 ∣ p*m := fun h =>
      no_excess hn excess_3_5_13_11 (pair_dvd u3513 h (by decide))
    have h31 : ¬31 ∣ p*m := fun h =>
      no_excess hn excess_3_5_13_31 (pair_dvd u3513 h (by decide))
    refine ⟨h11, Or.inl ⟨d9, u13, ?_, h31⟩⟩
    have d25 : 25 ∣ m := by
      by_contra hx
      exact h31 (from_exact (q := 5) (e := 1) hn hc (by decide) d5 hx
        (by decide) (by decide) (by decide))
    by_contra hx
    exact h11 (from_exact (q := 5) (e := 2) hn hc (by decide) d25 hx
      (by decide) (by decide) (by decide))

private theorem seven_eleven {p m t : ℕ} (hn : Nat.Perfect (p^(6*t+5)*m^2))
    (hc : p.Coprime m) (d3 : 3 ∣ m) (h5 : ¬5 ∣ p*m) (d7 : 7 ∣ m) (d11 : 11 ∣ m) :
    9 ∣ m ∧ 49 ∣ m ∧ 1331 ∣ m ∧ ¬13 ∣ p*m ∧ ¬19 ∣ p*m := by
  have u3 := dvd_mul_of_dvd_right d3 p
  have u7 := dvd_mul_of_dvd_right d7 p
  have u11 := dvd_mul_of_dvd_right d11 p
  have h13 : ¬13 ∣ p*m := by
    intro u13
    by_cases d49 : 49 ∣ m
    · have u := pair_dvd u3 (dvd_mul_of_dvd_right d49 p) (by decide)
      exact no_excess hn excess_3_49_11_13 (pair_dvd (pair_dvd u u11 (by decide)) u13 (by decide))
    · have u19 : 19 ∣ p*m := from_exact (q := 7) (e := 1) hn hc (by decide) d7 d49
        (by decide) (by decide) (by decide)
      have u := pair_dvd (pair_dvd u3 u7 (by decide)) u11 (by decide)
      exact no_excess hn excess_3_7_11_13_19
        (pair_dvd (pair_dvd u u13 (by decide)) u19 (by decide))
  have d9 : 9 ∣ m := by
    by_contra hx
    exact h13 (from_exact (q := 3) (e := 1) hn hc (by decide) d3 hx (by decide)
      (by decide) (by decide))
  have h19 : ¬19 ∣ p*m := by
    intro u19
    have u := pair_dvd (pair_dvd (dvd_mul_of_dvd_right d9 p) u7 (by decide)) u11 (by decide)
    exact no_excess hn excess_9_7_11_19 (pair_dvd u u19 (by decide))
  have d49 : 49 ∣ m := by
    by_contra hx
    exact h19 (from_exact (q := 7) (e := 1) hn hc (by decide) d7 hx (by decide)
      (by decide) (by decide))
  have d121 : 121 ∣ m := by
    by_contra hx
    exact h19 (from_exact (q := 11) (e := 1) hn hc (by decide) d11 hx (by decide)
      (by decide) (by decide))
  refine ⟨d9, d49, ?_, h13, h19⟩
  by_contra hx
  exact h5 (from_exact (q := 11) (e := 2) hn hc (by decide) d121 hx (by decide)
    (by decide) (by decide))

theorem solution (p m t : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1)
    (hpm : ¬ p ∣ m) (hn : Nat.Perfect (p ^ (6*t+5) * m ^ 2)) :
    3 ∣ m ∧ p ≠ 5 ∧ (p % 7 ≠ 1 → 7 ∣ m) ∧
    ((5 ∣ m ∧ p % 7 = 1 ∧ ¬7 ∣ m ∧ ¬11 ∣ p*m ∧
        ((¬9 ∣ m ∧ 13 ∣ p*m ∧ 125 ∣ m ∧ ¬31 ∣ p*m) ∨
         (27 ∣ m ∧ ¬13 ∣ p*m))) ∨
     (¬5 ∣ p*m ∧ p % 5 ≠ 4 ∧
        (7 ∣ m → 11 ∣ m → 9 ∣ m ∧ 49 ∣ m ∧ 1331 ∣ m ∧ ¬13 ∣ p*m ∧ ¬19 ∣ p*m))) := by
  have hc := hp.coprime_iff_not_dvd.mpr hpm
  have e3 : ¬3 ∣ p := not_special hp hp4 (by decide) (by decide)
  have e7 : ¬7 ∣ p := not_special hp hp4 (by decide) (by decide)
  have d3 : 3 ∣ m := by
    apply first_factor hn hc hp (by decide) (by decide) e3
    have hz : p % 3 ≠ 0 := mt Nat.dvd_iff_mod_eq_zero.mpr e3
    have hu : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hu with h | h <;> rw [h] <;> decide
  have f7 : p % 7 ≠ 1 → 7 ∣ m := by
    intro h1
    apply first_factor hn hc hp (by decide) (by decide) e7
    have hz : p % 7 ≠ 0 := mt Nat.dvd_iff_mod_eq_zero.mpr e7
    have hu : p % 7 = 2 ∨ p % 7 = 3 ∨ p % 7 = 4 ∨ p % 7 = 5 ∨ p % 7 = 6 := by omega
    rcases hu with h | h | h | h | h <;> rw [h] <;> decide
  have disjoint : 5 ∣ p*m → ¬7 ∣ m := by
    intro u5 d7
    have u35 := pair_dvd (dvd_mul_of_dvd_right d3 p) u5 (by decide)
    exact no_excess hn excess_3_5_7 (pair_dvd u35 (dvd_mul_of_dvd_right d7 p) (by decide))
  have np : p ≠ 5 := by
    intro h
    subst p
    exact disjoint (dvd_mul_right 5 m) (f7 (by decide))
  refine ⟨d3, np, f7, ?_⟩
  by_cases d5 : 5 ∣ m
  · have n7 := disjoint (dvd_mul_of_dvd_right d5 p)
    exact Or.inl ⟨d5, Classical.byContradiction fun h => n7 (f7 h), n7, five_present hn hc d3 d5⟩
  · have hp5 : Nat.Prime 5 := by decide
    have e5 : ¬5 ∣ p := fun h => np ((Nat.prime_dvd_prime_iff_eq hp5 hp).mp h).symm
    have u5 : ¬5 ∣ p*m := fun h => d5 ((hp5.dvd_mul.mp h).resolve_left e5)
    refine Or.inr ⟨u5, ?_, seven_eleven hn hc d3 u5⟩
    intro h
    exact d5 (first_factor hn hc hp hp5 (by decide) e5 (by rw [h]; decide))
