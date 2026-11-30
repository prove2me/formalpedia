-- Prove2me | solution 1 for LL_S72PerronWindow.leaf_coeff_divisor
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-27T18:13:35.464907+00:00
-- url     : https://prove2.me/submissions/c51bcae4-4ae4-4575-8643-03917c4df8b1

import Mathlib
import Definitions.hex_c2.hex_c7.Def_LL_S72PerronWindow_rightInterval

open Classical Complex
open scoped BigOperators
open MeasureTheory

namespace Sol_LL_S72PerronWindow

open LL_S72PerronWindow

lemma coeffDiv_factor_bound {δ : ℝ} (hδ : 0 < δ) (p a : ℕ) (hp : 2 ≤ p) :
    ((a : ℝ) + 1) ≤ (if (p : ℝ) < 2 ^ (1 / δ) then 1 + 1 / (δ * Real.log 2) else 1) *
      ((p : ℝ) ^ a) ^ δ := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpow : ((p : ℝ) ^ a) ^ δ = ((p : ℝ) ^ δ) ^ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0, mul_comm, Real.rpow_mul hp0, Real.rpow_natCast]
  rw [hpow]
  have hpδ1 : 1 ≤ (p : ℝ) ^ δ := Real.one_le_rpow (by linarith) hδ.le
  have bern : 1 + (a : ℝ) * ((p : ℝ) ^ δ - 1) ≤ ((p : ℝ) ^ δ) ^ a := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ (p : ℝ) ^ δ - 1 by linarith) a
    simpa using this
  split_ifs with h
  · have hl : 0 < δ * Real.log 2 := mul_pos hδ (Real.log_pos (by norm_num))
    have h2 : 1 + δ * Real.log 2 ≤ (p : ℝ) ^ δ := by
      have e1 : δ * Real.log 2 + 1 ≤ Real.exp (δ * Real.log 2) := Real.add_one_le_exp _
      have e2 : Real.exp (δ * Real.log 2) = (2 : ℝ) ^ δ := by
        rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
      have e3 : (2 : ℝ) ^ δ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by norm_num) hp2 hδ.le
      linarith
    set L := δ * Real.log 2 with hL
    have hA : 1 + (a : ℝ) * L ≤ ((p : ℝ) ^ δ) ^ a := by
      have : (a : ℝ) * L ≤ (a : ℝ) * ((p : ℝ) ^ δ - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg a)
      linarith
    have hM : (a : ℝ) + 1 ≤ (1 + 1 / L) * (1 + (a : ℝ) * L) := by
      have e : (1 + 1 / L) * (1 + (a : ℝ) * L) = 1 + (a : ℝ) * L + 1 / L + a := by
        field_simp; ring
      rw [e]
      have : 0 ≤ (a : ℝ) * L := by positivity
      have : 0 < 1 / L := by positivity
      linarith
    calc (a : ℝ) + 1 ≤ (1 + 1 / L) * (1 + (a : ℝ) * L) := hM
      _ ≤ (1 + 1 / L) * ((p : ℝ) ^ δ) ^ a :=
          mul_le_mul_of_nonneg_left hA (by positivity)
  · push_neg at h
    have h2 : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) h hδ.le
    have h4 : 1 + (a : ℝ) ≤ (2 : ℝ) ^ a := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) a
      norm_num at this
      linarith
    have h3 : (2 : ℝ) ^ a ≤ ((p : ℝ) ^ δ) ^ a := pow_le_pow_left₀ (by norm_num) h2 a
    linarith

lemma coeffDiv_divisor_bound {δ : ℝ} (hδ : 0 < δ) : ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, n ≠ 0 →
    ((n.divisors.card : ℕ) : ℝ) ≤ D * (n : ℝ) ^ δ := by
  set M := 1 + 1 / (δ * Real.log 2) with hM
  have hM1 : 1 ≤ M := by
    have : 0 < δ * Real.log 2 := mul_pos hδ (Real.log_pos (by norm_num))
    have : 0 < 1 / (δ * Real.log 2) := by positivity
    linarith
  set P0 := ⌈(2 : ℝ) ^ (1 / δ)⌉₊ with hP0
  refine ⟨M ^ P0, by positivity, fun n hn => ?_⟩
  set F : ℕ → ℝ := fun p => if (p : ℝ) < 2 ^ (1 / δ) then M else 1 with hF
  have hcard : ((n.divisors.card : ℕ) : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn]; push_cast; rfl
  have hn' : (n : ℝ) ^ δ = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ δ := by
    rw [Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    congr 1
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    push_cast; rfl
  have hstep : ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) ≤
      ∏ p ∈ n.primeFactors, (F p * ((p : ℝ) ^ (n.factorization p)) ^ δ) := by
    apply Finset.prod_le_prod (fun p _ => by positivity)
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    simpa [hF, hM] using coeffDiv_factor_bound hδ p (n.factorization p) hp2
  have hFprod : ∏ p ∈ n.primeFactors, F p ≤ M ^ P0 := by
    rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors
      (fun p : ℕ => (p : ℝ) < 2 ^ (1 / δ))]
    have h1 : ∏ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < 2 ^ (1 / δ)), F p =
        M ^ (n.primeFactors.filter (fun p : ℕ => (p : ℝ) < 2 ^ (1 / δ))).card := by
      rw [Finset.prod_congr rfl (g := fun _ => M) (fun p hp => by
        simp only [Finset.mem_filter] at hp; simp only [hF, if_pos hp.2])]
      exact Finset.prod_const M
    have h2 : ∏ p ∈ n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) < 2 ^ (1 / δ)), F p = 1 := by
      apply Finset.prod_eq_one
      intro p hp; simp only [Finset.mem_filter] at hp; simp only [hF, if_neg hp.2]
    rw [h1, h2, mul_one]
    apply pow_le_pow_right₀ hM1
    calc (n.primeFactors.filter (fun p : ℕ => (p : ℝ) < 2 ^ (1 / δ))).card
        ≤ (Finset.range P0).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter] at hp
          rw [Finset.mem_range]
          have : (p : ℝ) < P0 := lt_of_lt_of_le hp.2 (Nat.le_ceil _)
          exact_mod_cast this
      _ = P0 := Finset.card_range P0
  rw [hcard, hn']
  calc _ ≤ _ := hstep
    _ = (∏ p ∈ n.primeFactors, F p) *
          ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ δ :=
        Finset.prod_mul_distrib
    _ ≤ M ^ P0 * ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ δ :=
        mul_le_mul_of_nonneg_right hFprod (Finset.prod_nonneg (fun p _ => by positivity))

theorem leaf_coeff_divisor (b : ℝ → ℕ → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hb : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ m ∈ rightInterval ε x,
      |b x m| ≤ K * (x ^ (11 / 20 + ε)) ^ (1 / 200 : ℝ) := by
  obtain ⟨C0, hC0⟩ := hb
  set C1 := max C0 0 with hC1
  have hC1nn : 0 ≤ C1 := le_max_right _ _
  have hbd : ∀ x k, |b x k| ≤ C1 * ((k.divisors.card : ℕ) : ℝ) ^ B := fun x k =>
    (hC0 x k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hfacts : ∀ x : ℝ, 1 ≤ x → ∀ m ∈ rightInterval ε x,
      m ≠ 0 ∧ (1 : ℝ) ≤ ((m.divisors.card : ℕ) : ℝ) ∧ (m : ℝ) ≤ 2 * x ^ (11 / 20 + ε) ∧
        1 ≤ x ^ (11 / 20 + ε) := by
    intro x hx m hm
    simp only [rightInterval, Finset.mem_Ioc] at hm
    have hY1 : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx (by linarith)
    have hm0 : m ≠ 0 := by omega
    refine ⟨hm0, ?_, (Nat.le_floor_iff (by positivity)).1 hm.2, hY1⟩
    have : 1 ≤ m.divisors.card := Finset.card_pos.2 ⟨1, Nat.one_mem_divisors.2 hm0⟩
    exact_mod_cast this
  rcases le_or_gt B 0 with hB | hB
  · refine ⟨C1, hC1nn, 1, fun x hx m hm => ?_⟩
    obtain ⟨_, hd1, _, hY1⟩ := hfacts x hx m hm
    have hZ : 1 ≤ (x ^ (11 / 20 + ε)) ^ (1 / 200 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
    calc |b x m| ≤ C1 * ((m.divisors.card : ℕ) : ℝ) ^ B := hbd x m
      _ ≤ C1 * 1 :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hd1 hB) hC1nn
      _ ≤ C1 * (x ^ (11 / 20 + ε)) ^ (1 / 200 : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) hC1nn
  · obtain ⟨D, hD, hDb⟩ := coeffDiv_divisor_bound (show 0 < 1 / (200 * B) by positivity)
    refine ⟨C1 * D ^ B * 2, by positivity, 1, fun x hx m hm => ?_⟩
    obtain ⟨hm0, _, hm2, hY1⟩ := hfacts x hx m hm
    set Y := x ^ (11 / 20 + ε) with hY
    have hd := hDb m hm0
    have hmpos : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : ((m.divisors.card : ℕ) : ℝ) ^ B ≤ (D * (m : ℝ) ^ (1 / (200 * B))) ^ B :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hd hB.le
    have h2 : (D * (m : ℝ) ^ (1 / (200 * B))) ^ B = D ^ B * (m : ℝ) ^ (1 / 200 : ℝ) := by
      rw [Real.mul_rpow hD.le (by positivity), ← Real.rpow_mul hmpos,
        show 1 / (200 * B) * B = 1 / 200 by field_simp]
    have h3 : (m : ℝ) ^ (1 / 200 : ℝ) ≤ (2 * Y) ^ (1 / 200 : ℝ) :=
      Real.rpow_le_rpow hmpos hm2 (by norm_num)
    have h4 : (2 * Y) ^ (1 / 200 : ℝ) ≤ 2 * Y ^ (1 / 200 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      have : (2 : ℝ) ^ (1 / 200 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 200 : ℝ) ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h5 : ((m.divisors.card : ℕ) : ℝ) ^ B ≤ D ^ B * (2 * Y ^ (1 / 200 : ℝ)) := by
      calc ((m.divisors.card : ℕ) : ℝ) ^ B ≤ (D * (m : ℝ) ^ (1 / (200 * B))) ^ B := h1
        _ = D ^ B * (m : ℝ) ^ (1 / 200 : ℝ) := h2
        _ ≤ D ^ B * (2 * Y ^ (1 / 200 : ℝ)) :=
            mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)
    calc |b x m| ≤ C1 * ((m.divisors.card : ℕ) : ℝ) ^ B := hbd x m
      _ ≤ C1 * (D ^ B * (2 * Y ^ (1 / 200 : ℝ))) := mul_le_mul_of_nonneg_left h5 hC1nn
      _ = C1 * D ^ B * 2 * Y ^ (1 / 200 : ℝ) := by ring

end Sol_LL_S72PerronWindow

open LL_S72PerronWindow in
theorem solution (b : ℝ → ℕ → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hb : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ m ∈ rightInterval ε x,
      |b x m| ≤ K * (x ^ (11 / 20 + ε)) ^ (1 / 200 : ℝ) := Sol_LL_S72PerronWindow.leaf_coeff_divisor b hε hb
