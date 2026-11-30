-- Prove2me | solution 1 for RecoveryStorage3SUM.Adaptive.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:05:49.698102+00:00
-- url     : https://prove2.me/submissions/a531c9c3-08d4-4287-9045-066922800340

import Mathlib
import Definitions.hex_f6.hex_e2.Def_RecoveryStorage3SUM_Adaptive_Protocol
import Definitions.hex_20.hex_f8.Def_RecoveryStorage3SUM_Adaptive_Laws

set_option autoImplicit false

namespace RS3_P

open Nat Finset

/-- Small-prime part of the central binomial coefficient (Erdős). -/
lemma small_part_le (n : ℕ) (n_large : 2 < n) :
    ∏ p ∈ Finset.range (2 * n / 3 + 1), p ^ (centralBinom n).factorization p ≤
      (2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) := by
  have n_pos : 0 < n := (Nat.zero_le _).trans_lt n_large
  have n2_pos : 1 ≤ 2 * n := mul_pos (zero_lt_two' ℕ) n_pos
  let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
  let f x := x ^ n.centralBinom.factorization x
  have : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h; dsimp only [f]
    rw [factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
  show ∏ x ∈ Finset.range (2 * n / 3 + 1), f x ≤ _
  rw [← this, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ sqrt (2 * n))]
  apply mul_le_mul'
  · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
    · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
    have : (Finset.Icc 1 (sqrt (2 * n))).card = sqrt (2 * n) := by rw [card_Icc, Nat.add_sub_cancel]
    rw [Finset.prod_const]
    refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
  · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
    refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
    refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
    exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le

/-- Large-prime part: only primes in `(n, 2n]` contribute, each at most once. -/
lemma large_part_le (n : ℕ) (n_large : 2 < n) :
    ∏ p ∈ Finset.Ico (2 * n / 3 + 1) (2 * n + 1), p ^ (centralBinom n).factorization p ≤
      ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p := by
  classical
  have hsq : sqrt (2 * n) ≤ n := by
    exact (Nat.sqrt_lt'.mpr (by nlinarith)).le
  calc ∏ p ∈ Finset.Ico (2 * n / 3 + 1) (2 * n + 1), p ^ (centralBinom n).factorization p
      ≤ ∏ p ∈ Finset.Ico (2 * n / 3 + 1) (2 * n + 1), (if Nat.Prime p ∧ n < p then p else 1) := by
        apply Finset.prod_le_prod' fun p hp => ?_
        rw [Finset.mem_Ico] at hp
        by_cases hpr : Nat.Prime p
        · by_cases hnp : n < p
          · rw [if_pos ⟨hpr, hnp⟩]
            refine (pow_right_mono₀ hpr.one_lt.le ?_).trans (pow_one p).le
            apply Nat.factorization_choose_le_one
            have : sqrt (2 * n) < p := lt_of_le_of_lt hsq hnp
            exact sqrt_lt'.mp this
          · rw [if_neg (fun h => hnp h.2)]
            have hle : p ≤ n := le_of_not_gt hnp
            have hbig : 2 * n < 3 * p := by
              have := hp.1
              omega
            rw [factorization_centralBinom_of_two_mul_self_lt_three_mul n_large hle hbig, pow_zero]
        · rw [if_neg (fun h => hpr h.1), factorization_eq_zero_of_not_prime _ hpr, pow_zero]
    _ = ∏ p ∈ (Finset.Ico (2 * n / 3 + 1) (2 * n + 1)).filter (fun p => Nat.Prime p ∧ n < p), p := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    _ = ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p := by
        congr 1
        ext p
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨_, h2⟩, h3, h4⟩; exact ⟨⟨h4, by omega⟩, h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, by omega⟩, h3, h1⟩

/-- `4^n < n · (2n)^{√(2n)} · 4^{2n/3} · (2n)^k`, where `k` is the number of primes in `(n, 2n]`. -/
lemma key_ineq (n : ℕ) (n_large : 4 ≤ n) :
    4 ^ n < n * ((2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) *
      (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card) := by
  have h1 := Nat.four_pow_lt_mul_centralBinom n n_large
  have h2 : centralBinom n ≤ (2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) *
      (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
    rw [← Nat.prod_pow_factorization_centralBinom n,
      ← Finset.prod_range_mul_prod_Ico _ (by omega : 2 * n / 3 + 1 ≤ 2 * n + 1)]
    apply Nat.mul_le_mul (small_part_le n (by omega))
    refine (large_part_le n (by omega)).trans ?_
    apply Finset.prod_le_pow_card
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    exact hp.1.2
  exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ h2)

/-- Chebyshev-type lower bound: for large `n`, there are at least `n / (10 log(2n))` primes in `(n, 2n]`. -/
lemma primes_Ioc_ge : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    (n : ℝ) / (10 * Real.log (2 * n)) ≤ (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) := by
  refine ⟨20000000, fun n hn => ?_⟩
  set k := ((Finset.Ioc n (2 * n)).filter Nat.Prime).card
  have hn4 : 4 ≤ n := by omega
  have hineq := key_ineq n hn4
  have hnR : (20000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have h2n : (0 : ℝ) < 2 * n := by linarith
  -- take logs
  have hlog := Real.log_lt_log (by positivity) (by exact_mod_cast hineq :
    ((4 ^ n : ℕ) : ℝ) < ((n * ((2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ k) : ℕ) : ℝ))
  push_cast at hlog
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at hlog
  -- bounds
  set L := Real.log (2 * (n : ℝ)) with hL
  have hLpos : 0 < L := Real.log_pos (by linarith)
  have hsqrt : ((sqrt (2 * n) : ℕ) : ℝ) ≤ Real.sqrt (2 * n) := by
    have := Real.nat_sqrt_le_real_sqrt (a := 2 * n)
    push_cast at this; exact this
  have h23 : (((2 * n / 3 : ℕ)) : ℝ) ≤ 2 * n / 3 := by
    have := Nat.cast_div_le (α := ℝ) (m := 2 * n) (n := 3)
    push_cast at this; exact this
  have hlogn : Real.log n ≤ L := Real.log_le_log hnpos (by linarith)
  have hlog4 : (1.38 : ℝ) < Real.log 4 := by
    have := Real.log_two_gt_d9
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [h4]; linarith
  have hlog4' : Real.log 4 < 1.39 := by
    have := Real.log_two_lt_d9
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [h4]; linarith
  -- u = (2n)^{1/4}
  set u := Real.sqrt (Real.sqrt (2 * n)) with hu
  have hs : Real.sqrt (2 * n) = u ^ 2 := by
    rw [hu, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have h2nu : (2 * n : ℝ) = u ^ 4 := by
    have : u ^ 4 = (u ^ 2) ^ 2 := by ring
    rw [this, ← hs, Real.sq_sqrt h2n.le]
  have hupos : 0 < u := by
    rw [hu]; exact Real.sqrt_pos.2 (Real.sqrt_pos.2 h2n)
  have hLu : L ≤ 4 * u := by
    rw [hL, h2nu, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hupos
    push_cast; linarith
  have hu70 : 70 ≤ u := by
    by_contra h
    push Not at h
    have : u ^ 4 < 70 ^ 4 := by
      apply pow_lt_pow_left₀ h hupos.le (by norm_num)
    nlinarith
  -- main: k * L ≥ n log4 / 3 - L - u^2 L
  have hk : (n : ℝ) * Real.log 4 - Real.log n - Real.sqrt (2 * n) * L - 2 * n / 3 * Real.log 4
      < k * L := by
    have e1 : ((sqrt (2 * n) : ℕ) : ℝ) * L ≤ Real.sqrt (2 * n) * L :=
      mul_le_mul_of_nonneg_right hsqrt hLpos.le
    have e2 : (((2 * n / 3 : ℕ)) : ℝ) * Real.log 4 ≤ 2 * n / 3 * Real.log 4 :=
      mul_le_mul_of_nonneg_right h23 (by linarith)
    have : Real.log (2 * (n : ℝ)) = L := rfl
    linarith
  rw [hs] at hk
  have hfin : (n : ℝ) / 10 ≤ k * L := by
    have : u ^ 2 * L ≤ 4 * u ^ 3 := by nlinarith
    have hn' : (n : ℝ) = u ^ 4 / 2 := by linarith
    have a1 : (n : ℝ) * Real.log 4 ≥ 1.38 * n := by nlinarith
    have a2 : u ^ 4 ≥ 70 * u ^ 3 := by nlinarith [pow_pos hupos 3]
    have a3 : u ^ 3 ≥ u := by nlinarith
    have a4 : Real.log n ≤ 4 * u := le_trans hlogn hLu
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  linarith


/-- Primes in `[⌈R⌉, ⌊2R⌋]`: at least `R / (40 log R)` for large real `R`. -/
lemma primes_Icc_ge : ∃ R₀ : ℝ, 2 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
    R / (40 * Real.log R) ≤ (((Finset.Icc ⌈R⌉₊ ⌊2 * R⌋₊).filter Nat.Prime).card : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := primes_Ioc_ge
  refine ⟨(n₀ : ℝ) + 4, by have := (Nat.cast_nonneg n₀ : (0:ℝ) ≤ n₀); linarith, fun R hR => ?_⟩
  have hR2 : 2 ≤ R := by have : (0:ℝ) ≤ n₀ := Nat.cast_nonneg _; linarith
  set m := ⌈R⌉₊ - 1 with hm
  have hceil1 : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
  have hceil2 : (⌈R⌉₊ : ℝ) < R + 1 := Nat.ceil_lt_add_one (by linarith)
  have hc1 : 1 ≤ ⌈R⌉₊ := by
    have : (1 : ℝ) ≤ ⌈R⌉₊ := by linarith
    exact_mod_cast this
  have hmR : (m : ℝ) = (⌈R⌉₊ : ℝ) - 1 := by
    rw [hm, Nat.cast_sub hc1]; simp
  have hmn : n₀ ≤ m := by
    have : (n₀ : ℝ) ≤ m := by rw [hmR]; linarith
    exact_mod_cast this
  have hsub : (Finset.Ioc m (2 * m)).filter Nat.Prime ⊆ (Finset.Icc ⌈R⌉₊ ⌊2 * R⌋₊).filter Nat.Prime := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hx ⊢
    refine ⟨⟨by omega, ?_⟩, hx.2⟩
    apply Nat.le_floor
    have : (x : ℝ) ≤ 2 * m := by exact_mod_cast hx.1.2
    rw [hmR] at this
    linarith
  have hcard := hn₀ m hmn
  have hmpos : (1 : ℝ) ≤ m := by rw [hmR]; linarith
  have hm_half : R / 2 ≤ m := by rw [hmR]; linarith
  have hlogR : 0 < Real.log R := Real.log_pos (by linarith)
  have hlog2m : 0 < Real.log (2 * m) := Real.log_pos (by linarith)
  have hlogle : Real.log (2 * m) ≤ 2 * Real.log R := by
    rw [← Real.log_rpow (by linarith)]
    apply Real.log_le_log (by linarith)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast
    rw [hmR]; nlinarith [hceil2, hR2]
  calc R / (40 * Real.log R) = (R / 2) / (20 * Real.log R) := by field_simp; ring
    _ ≤ m / (10 * Real.log (2 * m)) := by
        apply div_le_div₀ (by linarith) hm_half (by positivity) (by linarith)
    _ ≤ _ := hcard
    _ ≤ _ := by exact_mod_cast Finset.card_le_card hsub

lemma primes_Icc_nonempty (R : ℝ) (hR : 2 ≤ R) :
    ((Finset.Icc ⌈R⌉₊ ⌊2 * R⌋₊).filter Nat.Prime).Nonempty := by
  set m := ⌈R⌉₊ - 1 with hm
  have hceil1 : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
  have hceil2 : (⌈R⌉₊ : ℝ) < R + 1 := Nat.ceil_lt_add_one (by linarith)
  have hc1 : 2 ≤ ⌈R⌉₊ := by
    have : (2 : ℝ) ≤ ⌈R⌉₊ := by linarith
    exact_mod_cast this
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  refine ⟨p, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨by omega, ?_⟩, hp⟩
  apply Nat.le_floor
  have hmR : (m : ℝ) = (⌈R⌉₊ : ℝ) - 1 := by
    rw [hm, Nat.cast_sub (by omega : 1 ≤ ⌈R⌉₊)]; simp
  have : (p : ℝ) ≤ 2 * m := by exact_mod_cast h2
  rw [hmR] at this; linarith

/-- Distinct primes `≥ R` dividing a nonzero integer: at most `log|w| / log R` of them. -/
lemma card_prime_divisors (s : Finset ℕ) (w : ℤ) (hw : w ≠ 0) (R : ℝ) (hR : 1 < R)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ R ≤ p ∧ (p : ℤ) ∣ w) :
    (s.card : ℝ) * Real.log R ≤ Real.log (w.natAbs : ℝ) := by
  have hdvd : ∏ p ∈ s, p ∣ w.natAbs := by
    apply Finset.prod_primes_dvd
    · intro a ha; exact (hs a ha).1.prime
    · intro a ha; exact Int.natCast_dvd.mp (hs a ha).2.2
  have hpos : 0 < w.natAbs := Int.natAbs_pos.mpr hw
  have hle : ∏ p ∈ s, p ≤ w.natAbs := Nat.le_of_dvd hpos hdvd
  have hR0 : 0 < R := by linarith
  have h1 : R ^ s.card ≤ ∏ p ∈ s, (p : ℝ) := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _ => hR0.le) (fun p hp => (hs p hp).2.1)
  have h2 : ∏ p ∈ s, (p : ℝ) ≤ (w.natAbs : ℝ) := by rw [← Nat.cast_prod]; exact_mod_cast hle
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (h1.trans h2)

open RecoveryStorage3SUM.Adaptive in
theorem main (H κ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (R : ℝ) (u v : ℤ), u ≠ v →
      PolyBounded H κ n u → PolyBounded H κ n v →
      2 ≤ R → R ≤ (H : ℝ) * ((n : ℝ) + 2) ^ κ →
      unifProb ((Finset.Icc ⌈R⌉₊ ⌊2 * R⌋₊).filter Nat.Prime) (fun p => (p : ℤ) ∣ u - v) ≤
        C * Real.log ((n : ℝ) + 2) / R := by
  obtain ⟨R₀, hR₀2, hR₀⟩ := primes_Icc_ge
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set A : ℝ := Real.log (2 * (H : ℝ) + 2) / Real.log 2 + κ with hA
  have hA0 : 0 ≤ A := by
    have : 0 ≤ Real.log (2 * (H : ℝ) + 2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg H : (0:ℝ) ≤ H)])
    positivity
  refine ⟨40 * A + R₀ / Real.log 2 + 1, by positivity, ?_⟩
  intro n R u v huv hu hv hR2 _
  unfold unifProb
  rw [Finset.filter_congr_decidable]
  set S := (Finset.Icc ⌈R⌉₊ ⌊2 * R⌋₊).filter Nat.Prime with hS
  set D := S.filter (fun p : ℕ => (p : ℤ) ∣ u - v) with hD
  have hSne := primes_Icc_nonempty R hR2
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
  have hDS : (D.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hL2 : Real.log 2 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by norm_num) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  have hLpos : 0 < Real.log ((n : ℝ) + 2) := lt_of_lt_of_le hl2 hL2
  have hRpos : 0 < R := by linarith
  have hC1 : 0 ≤ 40 * A * Real.log ((n : ℝ) + 2) / R := by positivity
  by_cases hbig : R₀ ≤ R
  · -- large R: Chebyshev
    have hcheb := hR₀ R hbig
    have hlogR : 0 < Real.log R := Real.log_pos (by linarith)
    -- numerator
    have hw : u - v ≠ 0 := sub_ne_zero.mpr huv
    have hnum := card_prime_divisors D (u - v) hw R (by linarith) (by
      intro p hp
      simp only [hD, hS, Finset.mem_filter, Finset.mem_Icc] at hp
      refine ⟨hp.1.2, le_trans (Nat.le_ceil R) (by exact_mod_cast hp.1.1.1), hp.2⟩)
    -- bound on |u - v|
    have habs : ((u - v).natAbs : ℝ) ≤ 2 * (H : ℝ) * ((n : ℝ) + 2) ^ κ := by
      unfold PolyBounded at hu hv
      have h1 : |u - v| ≤ |u| + |v| := abs_sub _ _
      have h3 : ((u - v).natAbs : ℝ) = (((|u - v| : ℤ)) : ℝ) := by
        rw [Nat.cast_natAbs]
      have h4 : ((|u - v| : ℤ) : ℝ) ≤ ((2 * (H : ℤ) * ((n : ℤ) + 2) ^ κ : ℤ) : ℝ) := by
        exact_mod_cast (by linarith : |u - v| ≤ 2 * (H : ℤ) * ((n : ℤ) + 2) ^ κ)
      rw [h3]
      push_cast at h4 ⊢
      linarith
    have hnz : (0 : ℝ) < ((u - v).natAbs : ℝ) := by
      have := Int.natAbs_pos.mpr hw; exact_mod_cast this
    have hlogw : Real.log ((u - v).natAbs : ℝ) ≤ A * Real.log ((n : ℝ) + 2) := by
      have hH : (1 : ℝ) ≤ (u - v).natAbs := by
        have := Int.natAbs_pos.mpr hw; exact_mod_cast this
      have hpow : (0:ℝ) < ((n : ℝ) + 2) ^ κ := by positivity
      have hHpos : (0 : ℝ) < 2 * (H : ℝ) := by
        by_contra hc
        have : (H : ℝ) ≤ 0 := by linarith
        nlinarith
      calc Real.log ((u - v).natAbs : ℝ) ≤ Real.log (2 * (H : ℝ) * ((n : ℝ) + 2) ^ κ) :=
            Real.log_le_log hnz habs
        _ = Real.log (2 * (H : ℝ)) + κ * Real.log ((n : ℝ) + 2) := by
            rw [Real.log_mul hHpos.ne' hpow.ne', Real.log_pow]
        _ ≤ Real.log (2 * (H : ℝ) + 2) / Real.log 2 * Real.log ((n : ℝ) + 2) +
              κ * Real.log ((n : ℝ) + 2) := by
            have e1 : Real.log (2 * (H : ℝ)) ≤ Real.log (2 * (H : ℝ) + 2) :=
              Real.log_le_log hHpos (by linarith)
            have e2 : 0 ≤ Real.log (2 * (H : ℝ) + 2) := Real.log_nonneg (by linarith)
            have e3 : Real.log (2 * (H : ℝ) + 2) ≤
                Real.log (2 * (H : ℝ) + 2) / Real.log 2 * Real.log ((n : ℝ) + 2) := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
              exact mul_le_mul_of_nonneg_left hL2 e2
            linarith
        _ = A * Real.log ((n : ℝ) + 2) := by rw [hA]; ring
    -- combine: D ≤ A L / log R, S ≥ R/(40 log R)
    have hDle : (D.card : ℝ) ≤ A * Real.log ((n : ℝ) + 2) / Real.log R := by
      rw [le_div_iff₀ hlogR]; linarith
    calc (D.card : ℝ) / S.card ≤ (A * Real.log ((n : ℝ) + 2) / Real.log R) / (R / (40 * Real.log R)) := by
          apply div_le_div₀ (by positivity) hDle (by positivity) hcheb
      _ = 40 * A * Real.log ((n : ℝ) + 2) / R := by field_simp
      _ ≤ (40 * A + R₀ / Real.log 2 + 1) * Real.log ((n : ℝ) + 2) / R := by
          apply div_le_div_of_nonneg_right _ hRpos.le
          have : 0 ≤ (R₀ / Real.log 2 + 1) * Real.log ((n : ℝ) + 2) := by positivity
          nlinarith
  · -- small R: probability ≤ 1
    push Not at hbig
    have h1 : (D.card : ℝ) / S.card ≤ 1 := by rw [div_le_one hSpos]; exact hDS
    refine h1.trans ?_
    rw [le_div_iff₀ hRpos, one_mul]
    have : R₀ ≤ R₀ / Real.log 2 * Real.log ((n : ℝ) + 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      exact mul_le_mul_of_nonneg_left hL2 (by linarith)
    have h2 : 0 ≤ (40 * A + 1) * Real.log ((n : ℝ) + 2) := by positivity
    nlinarith

end RS3_P

open RecoveryStorage3SUM.Adaptive in
theorem solution (H κ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (R : ℝ) (u v : ℤ), u ≠ v →
      PolyBounded H κ n u → PolyBounded H κ n v →
      2 ≤ R → R ≤ (H : ℝ) * ((n : ℝ) + 2) ^ κ →
      unifProb ((Finset.Icc ⌈R⌉₊ ⌊2 * R⌋₊).filter Nat.Prime) (fun p => (p : ℤ) ∣ u - v) ≤
        C * Real.log ((n : ℝ) + 2) / R :=
  RS3_P.main H κ
