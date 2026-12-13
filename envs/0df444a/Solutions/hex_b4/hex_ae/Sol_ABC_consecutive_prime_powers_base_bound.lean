-- Prove2me | solution 1 for ABC.consecutive_prime_powers_base_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-13T08:29:18.660041+00:00
-- url     : https://prove2.me/submissions/406a5788-7750-485a-b50a-ab160ac505f7
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_07.hex_79.Thm_abc_conjecture_strong

open scoped BigOperators

namespace ABCCppBase

noncomputable def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

private lemma rad_le_self {n : ℕ} (hn : n ≠ 0) : rad n ≤ n := by
  have h : rad n ∣ n := by
    rw [show rad n = UniqueFactorizationMonoid.radical n from
      Nat.radical_eq_prod_primeFactors.symm]
    exact (Nat.radical_dvd_iff hn).2 (fun _ hp => hp)
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h

theorem base_bound :
    {b : ℕ | 1 < b ∧ ∃ a m n : ℕ, 1 < a ∧ 2 ≤ m ∧ 2 ≤ n ∧ a ^ m + 1 = b ^ n}.Finite := by
  classical
  obtain ⟨K, hKpos, hK⟩ := abc_conjecture_strong (1 / 10 : ℝ) (by norm_num)
  refine Set.Finite.subset (Set.finite_Iic (Nat.ceil (K ^ 6))) ?_
  rintro b ⟨hb, a, m, n, ha, hm, hn, heq⟩
  have ha2 : 2 ≤ a := ha
  have hb1 : 1 ≤ b := by omega
  -- exclude the exponent pair (2,2)
  have hmn : ¬(m = 2 ∧ n = 2) := by
    rintro ⟨rfl, rfl⟩
    have hsq : a ^ 2 < b ^ 2 := by omega
    have hlt : a < b := by
      by_contra hle
      push_neg at hle
      have h1 : b ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hle 2
      omega
    have h2 : (a + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  -- coprimality for the abc triple (a^m, 1, b^n)
  have hcop1 : Nat.Coprime (a ^ m) 1 := Nat.coprime_one_right _
  have hcop2 : Nat.Coprime 1 (b ^ n) := Nat.coprime_one_left _
  have hcop3 : Nat.Coprime (a ^ m) (b ^ n) := by
    have h := Nat.coprime_self_add_right.2 (Nat.coprime_one_right (a ^ m))
    rwa [heq] at h
  have habc := hK (a ^ m) 1 (b ^ n) (by positivity) (by norm_num) (by positivity)
    hcop1 hcop2 hcop3 (by omega)
  -- all primes of a^m * 1 * b^n divide a * b
  have hsub : (a ^ m * 1 * b ^ n).primeFactors ⊆ (a * b).primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    obtain ⟨hpp, hpdvd, -⟩ := hp
    rw [Nat.mem_primeFactors]
    refine ⟨hpp, ?_, by positivity⟩
    rcases hpp.dvd_mul.mp hpdvd with h | h
    · have hpa : p ∣ a := hpp.dvd_of_dvd_pow (by simpa using h)
      exact dvd_mul_of_dvd_left hpa b
    · have hpb : p ∣ b := hpp.dvd_of_dvd_pow h
      exact dvd_mul_of_dvd_right hpb a
  have hprod_le : (∏ p ∈ (a ^ m * 1 * b ^ n).primeFactors, (p : ℝ)) ≤ ((a * b : ℕ) : ℝ) := by
    have h1 : (∏ p ∈ (a ^ m * 1 * b ^ n).primeFactors, (p : ℝ)) ≤
        ∏ p ∈ (a * b).primeFactors, (p : ℝ) := by
      refine Finset.prod_le_prod_of_subset_of_one_le (f := fun p : ℕ => (p : ℝ)) hsub ?_ ?_
      · intro p _
        positivity
      · intro p hp _
        have := (Nat.mem_primeFactors.mp hp).1.one_lt
        exact_mod_cast this.le
    have h2 : ((rad (a * b) : ℕ) : ℝ) = ∏ p ∈ (a * b).primeFactors, (p : ℝ) := by
      unfold rad
      push_cast
      rfl
    have h3 : rad (a * b) ≤ a * b := rad_le_self (by positivity)
    calc (∏ p ∈ (a ^ m * 1 * b ^ n).primeFactors, (p : ℝ)) ≤
          ∏ p ∈ (a * b).primeFactors, (p : ℝ) := h1
      _ = ((rad (a * b) : ℕ) : ℝ) := h2.symm
      _ ≤ ((a * b : ℕ) : ℝ) := by exact_mod_cast h3
  -- abc turns into: b^n < K * (a*b)^(11/10)
  have hbn : ((b : ℝ)) ^ (n : ℝ) < K * ((a : ℝ) * (b : ℝ)) ^ ((11 : ℝ) / 10) := by
    have hcast : ((b ^ n : ℕ) : ℝ) = (b : ℝ) ^ (n : ℝ) := by
      push_cast
      exact (Real.rpow_natCast (b : ℝ) n).symm
    rw [← hcast]
    calc ((b ^ n : ℕ) : ℝ)
        < K * (∏ p ∈ (a ^ m * 1 * b ^ n).primeFactors, (p : ℝ)) ^ (1 + 1 / 10 : ℝ) := habc
      _ ≤ K * ((a * b : ℕ) : ℝ) ^ ((11 : ℝ) / 10) := by
          have h110 : (1 + 1 / 10 : ℝ) = 11 / 10 := by norm_num
          rw [h110]
          have hpow : (∏ p ∈ (a ^ m * 1 * b ^ n).primeFactors, (p : ℝ)) ^ ((11 : ℝ) / 10) ≤
              ((a * b : ℕ) : ℝ) ^ ((11 : ℝ) / 10) :=
            Real.rpow_le_rpow (by positivity) hprod_le (by norm_num)
          exact mul_le_mul_of_nonneg_left hpow hKpos.le
      _ = K * ((a : ℝ) * (b : ℝ)) ^ ((11 : ℝ) / 10) := by
          push_cast
          ring_nf
  -- a ≤ b^(n/m)
  have ha_b : (a : ℝ) ≤ (b : ℝ) ^ ((n : ℝ) / (m : ℝ)) := by
    have haR : (0 : ℝ) ≤ (a : ℝ) := by positivity
    have hbR : (0 : ℝ) ≤ (b : ℝ) := by positivity
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hpow1 : ((a : ℝ)) ^ ((m : ℝ)) < ((b : ℝ)) ^ ((n : ℝ)) := by
      have h : (a ^ m : ℕ) < b ^ n := by omega
      have hR : ((a : ℝ)) ^ m < ((b : ℝ)) ^ n := by exact_mod_cast h
      rw [Real.rpow_natCast, Real.rpow_natCast]
      exact hR
    have hpow2 : ((a : ℝ)) ^ ((m : ℝ)) ≤ (((b : ℝ) ^ ((n : ℝ) / (m : ℝ)))) ^ ((m : ℝ)) := by
      rw [← Real.rpow_mul hbR]
      have hmul : (n : ℝ) / (m : ℝ) * (m : ℝ) = (n : ℝ) := by
        field_simp
      rw [hmul]
      exact le_of_lt hpow1
    have hbase : (0 : ℝ) ≤ (b : ℝ) ^ ((n : ℝ) / (m : ℝ)) := by positivity
    exact (Real.rpow_le_rpow_iff haR hbase hmR).1 hpow2
  -- assemble the exponent
  have hchain : ((b : ℝ)) ^ (n : ℝ) <
      K * ((b : ℝ)) ^ ((n : ℝ) / (m : ℝ) * (11 / 10) + 11 / 10) := by
    calc ((b : ℝ)) ^ (n : ℝ) < K * ((a : ℝ) * (b : ℝ)) ^ ((11 : ℝ) / 10) := hbn
      _ = K * ((a : ℝ) ^ ((11 : ℝ) / 10) * (b : ℝ) ^ ((11 : ℝ) / 10)) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ K * (((b : ℝ) ^ ((n : ℝ) / (m : ℝ))) ^ ((11 : ℝ) / 10) *
            (b : ℝ) ^ ((11 : ℝ) / 10)) := by
          have h1 : (a : ℝ) ^ ((11 : ℝ) / 10) ≤
              ((b : ℝ) ^ ((n : ℝ) / (m : ℝ))) ^ ((11 : ℝ) / 10) :=
            Real.rpow_le_rpow (by positivity) ha_b (by norm_num)
          have h2 : (0 : ℝ) ≤ (b : ℝ) ^ ((11 : ℝ) / 10) := by positivity
          have h3 : (a : ℝ) ^ ((11 : ℝ) / 10) * (b : ℝ) ^ ((11 : ℝ) / 10) ≤
              ((b : ℝ) ^ ((n : ℝ) / (m : ℝ))) ^ ((11 : ℝ) / 10) *
                (b : ℝ) ^ ((11 : ℝ) / 10) :=
            mul_le_mul_of_nonneg_right h1 h2
          exact mul_le_mul_of_nonneg_left h3 hKpos.le
      _ = K * (b : ℝ) ^ ((n : ℝ) / (m : ℝ) * (11 / 10) + 11 / 10) := by
          rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (b : ℝ))]
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < (b : ℝ))]
  -- divide by the b-power
  have hstep : ((b : ℝ)) ^ ((n : ℝ) - ((n : ℝ) / (m : ℝ) * (11 / 10) + 11 / 10)) < K := by
    have hpos : (0 : ℝ) < (b : ℝ) ^ ((n : ℝ) / (m : ℝ) * (11 / 10) + 11 / 10) :=
      Real.rpow_pos_of_pos (by positivity) _
    rw [Real.rpow_sub (by positivity), div_lt_iff₀ hpos]
    exact hchain
  -- the exponent is at least 1/6
  have hexp : (1 : ℝ) / 6 ≤ (n : ℝ) - ((n : ℝ) / (m : ℝ) * (11 / 10) + 11 / 10) := by
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hz : (0 : ℝ) ≤ 30 * (m : ℝ) * (n : ℝ) - 33 * (n : ℝ) - 38 * (m : ℝ) := by
      rcases lt_or_eq_of_le hm with hgt | heq2
      · have hgtR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgt
        have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      · have hmR2 : (m : ℝ) = 2 := by exact_mod_cast heq2.symm
        have hn3 : (3 : ℕ) ≤ n := by
          have hne : n ≠ 2 := fun hh => hmn ⟨heq2.symm, hh⟩
          omega
        have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        nlinarith
    have hkey : (1 : ℝ) / 6 * (30 * (m : ℝ)) ≤
        ((n : ℝ) - ((n : ℝ) / (m : ℝ) * (11 / 10) + 11 / 10)) * (30 * (m : ℝ)) := by
      field_simp
      nlinarith
    have hm30 : (0 : ℝ) < 30 * (m : ℝ) := by positivity
    by_contra hcon
    push_neg at hcon
    have hlt : ((n : ℝ) - ((n : ℝ) / (m : ℝ) * (11 / 10) + 11 / 10)) * (30 * (m : ℝ)) <
        (1 : ℝ) / 6 * (30 * (m : ℝ)) := by
      exact mul_lt_mul_of_pos_right hcon hm30
    linarith
  -- conclude b < K^6
  have hb1R : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
  have h16 : ((b : ℝ)) ^ ((1 : ℝ) / 6) < K := by
    refine lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hb1R hexp) hstep
  have h6 : (((b : ℝ)) ^ ((1 : ℝ) / 6)) ^ ((6 : ℕ) : ℝ) < K ^ ((6 : ℕ) : ℝ) :=
    Real.rpow_lt_rpow (by positivity) h16 (by norm_num)
  have hleft : (((b : ℝ)) ^ ((1 : ℝ) / 6)) ^ ((6 : ℕ) : ℝ) = (b : ℝ) := by
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (b : ℝ))]
    have : (1 : ℝ) / 6 * ((6 : ℕ) : ℝ) = 1 := by
      push_cast
      norm_num
    rw [this, Real.rpow_one]
  have hright : K ^ ((6 : ℕ) : ℝ) = K ^ 6 := Real.rpow_natCast K 6
  rw [hleft, hright] at h6
  have hbox : b ≤ Nat.ceil (K ^ 6) := by
    have h1 : (b : ℝ) ≤ ((Nat.ceil (K ^ 6) : ℕ) : ℝ) := le_trans h6.le (Nat.le_ceil _)
    exact_mod_cast h1
  exact hbox

end ABCCppBase

open ABCCppBase

theorem solution :
    {b : ℕ | 1 < b ∧ ∃ a m n : ℕ, 1 < a ∧ 2 ≤ m ∧ 2 ≤ n ∧ a ^ m + 1 = b ^ n}.Finite :=
  base_bound
