-- Prove2me | solution 1 for CollatzFrontier.syracuse_cycle_deep_descent_count_bound
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-02T18:26:47.112164+00:00
-- url     : https://prove2.me/submissions/ce20d513-799c-49df-aefb-d2709ee72ab2

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0



lemma pm_fact_ge_one {n : ℕ} (h : Odd n) : 1 ≤ (3 * n + 1).factorization 2 := by
  have hdvd : 2 ∣ 3 * n + 1 := by
    rcases h with ⟨k, hk⟩
    use (3 * k + 2)
    omega
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega : 3 * n + 1 ≠ 0)).mp hdvd

lemma pm_mul (n : ℕ) : 2 ^ (3 * n + 1).factorization 2 * syracuseStep n = 3 * n + 1 := by
  simpa [syracuseStep] using (ordProj_mul_ordCompl_eq_self (3 * n + 1) 2)

lemma pm_step_odd (n : ℕ) : Odd (syracuseStep n) := by
  have hnot : ¬ 2 ∣ syracuseStep n := by
    simpa [syracuseStep] using (not_dvd_ordCompl Nat.prime_two (by omega : 3 * n + 1 ≠ 0))
  exact (Nat.not_even_iff_odd).mp (by
    intro he
    rcases he with ⟨r, hr⟩
    apply hnot
    use r
    omega)

lemma nondecreasing_valuation (x : ℕ) (hxodd : Odd x) (hx1 : 1 < x)
    (hle : syracuseStep x ≤ x) : 2 ≤ (3 * x + 1).factorization 2 := by
  have hvpos := pm_fact_ge_one hxodd
  by_contra hnot
  have hv1 : (3 * x + 1).factorization 2 = 1 := by omega
  have htwos : 2 * syracuseStep x = 3 * x + 1 := by simpa [hv1] using pm_mul x
  omega

lemma iterate_odd (m i : ℕ) (hmodd : Odd m) : Odd (syracuseStep^[i] m) := by
  induction i with
  | zero => simpa using hmodd
  | succ i ih => simpa [Function.iterate_succ_apply'] using (pm_step_odd (syracuseStep^[i] m))

lemma pred_of_min_valuation (m p i : ℕ) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ k : ℕ, m ≤ syracuseStep^[k] m)
    (hi : 0 < i) (hpred : syracuseStep^[i] m = m) :
    2 ≤ (3 * syracuseStep^[i - 1] m + 1).factorization 2 := by
  have hmpos : 0 < m := by
    rcases hmodd with ⟨k, hk⟩
    omega
  have hxodd : Odd (syracuseStep^[i - 1] m) := iterate_odd m (i - 1) hmodd
  have hmx : m ≤ syracuseStep^[i - 1] m := hmin (i - 1)
  have hx1 : 1 < syracuseStep^[i - 1] m := by omega
  have hs : syracuseStep^[i] m = syracuseStep (syracuseStep^[i - 1] m) := by
    cases i with
    | zero => omega
    | succ k => simp [Function.iterate_succ_apply']
  have hT : syracuseStep (syracuseStep^[i - 1] m) = m := by
    simpa [hs] using hpred
  have hle : syracuseStep (syracuseStep^[i - 1] m) ≤ syracuseStep^[i - 1] m := by
    rw [hT]
    exact hmin (i - 1)
  exact nondecreasing_valuation (syracuseStep^[i - 1] m) hxodd hx1 hle

lemma pred_of_min_mod_four (m p i : ℕ) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ k : ℕ, m ≤ syracuseStep^[k] m)
    (hi : 0 < i) (hpred : syracuseStep^[i] m = m) :
    (syracuseStep^[i - 1] m) % 4 = 1 := by
  let x := syracuseStep^[i - 1] m
  have hv : 2 ≤ (3 * x + 1).factorization 2 := by
    dsimp [x]
    exact pred_of_min_valuation m p i hmne hmodd hmin hi hpred
  have h4 : 4 ∣ 3 * x + 1 := by
    simpa using ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 3 * x + 1 ≠ 0)).mpr hv)
  have hmod : (3 * x + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
  have hxodd : Odd x := by
    dsimp [x]
    exact iterate_odd m (i - 1) hmodd
  rcases hxodd with ⟨k, hk⟩
  omega


lemma cycle_val_sum (m p i : ℕ) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ k : ℕ, m ≤ syracuseStep^[k] m)
    (hi : 0 < i) (hip : i ≤ p) (hpred : syracuseStep^[i] m = m) :
    p + 1 ≤ ∑ k ∈ Finset.range p, (3 * syracuseStep^[k] m + 1).factorization 2 := by
  let f := fun k => (3 * syracuseStep^[k] m + 1).factorization 2
  have hidx : i - 1 ∈ Finset.range p := by
    simp
    omega
  have hspecial : 2 ≤ f (i - 1) := by
    dsimp [f]
    exact pred_of_min_valuation m p i hmne hmodd hmin hi hpred
  have hpoint : ∀ k ∈ Finset.range p, (if k = i - 1 then 2 else 1) ≤ f k := by
    intro k hk
    by_cases hk' : k = i - 1
    · simp [hk', hspecial]
    · rw [if_neg hk']
      dsimp [f]
      exact pm_fact_ge_one (iterate_odd m k hmodd)
  have hsum := Finset.sum_le_sum hpoint
  have hsumg : (∑ k ∈ Finset.range p, (if k = i - 1 then 2 else 1)) = p + 1 := by
    calc
      (∑ k ∈ Finset.range p, (if k = i - 1 then 2 else 1))
          = ∑ k ∈ Finset.range p, (1 + (if k = i - 1 then 1 else 0)) := by
              apply Finset.sum_congr rfl
              intro k hk
              by_cases h : k = i - 1 <;> simp [h]
      _ = (∑ k ∈ Finset.range p, 1) + ∑ k ∈ Finset.range p, (if k = i - 1 then 1 else 0) := by
              rw [Finset.sum_add_distrib]
      _ = p + 1 := by simp [hidx]
  have hsum' : p + 1 ≤ ∑ k ∈ Finset.range p, f k := by omega
  simpa [f] using hsum'

lemma sum_ge_card_add_count (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ k ∈ s, 1 ≤ f k) :
    s.card + (s.filter (fun k => 2 ≤ f k)).card ≤ ∑ k ∈ s, f k := by
  have hpoint : ∀ k ∈ s, (if 2 ≤ f k then 2 else 1) ≤ f k := by
    intro k hk
    by_cases h2 : 2 ≤ f k
    · simp [h2]
    · simpa [h2] using h k hk
  have hsum := Finset.sum_le_sum hpoint
  have hsplit : (∑ k ∈ s, (if 2 ≤ f k then 2 else 1)) =
      (∑ k ∈ s, 1) + ∑ k ∈ s, (if 2 ≤ f k then 1 else 0) := by
    calc
      (∑ k ∈ s, (if 2 ≤ f k then 2 else 1))
          = ∑ k ∈ s, (1 + (if 2 ≤ f k then 1 else 0)) := by
              apply Finset.sum_congr rfl
              intro k hk
              by_cases h2 : 2 ≤ f k <;> simp [h2]
      _ = (∑ k ∈ s, 1) + ∑ k ∈ s, (if 2 ≤ f k then 1 else 0) := by rw [Finset.sum_add_distrib]
  have hcnt : (∑ k ∈ s, (if 2 ≤ f k then 1 else 0)) = (s.filter (fun k => 2 ≤ f k)).card := by
    simp
  have hone : (∑ k ∈ s, (1 : ℕ)) = s.card := by simp
  omega

lemma count_base (m p i : ℕ) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ k : ℕ, m ≤ syracuseStep^[k] m)
    (hi : 0 < i) (hip : i ≤ p) (hpred : syracuseStep^[i] m = m) :
    (p + (Finset.filter (fun k => 2 ≤ (3 * syracuseStep^[k] m + 1).factorization 2)
          (Finset.range p)).card
        ≤ ∑ k ∈ Finset.range p, (3 * syracuseStep^[k] m + 1).factorization 2) ∧
    1 ≤ (Finset.filter (fun k => 2 ≤ (3 * syracuseStep^[k] m + 1).factorization 2)
          (Finset.range p)).card := by
  let f := fun k => (3 * syracuseStep^[k] m + 1).factorization 2
  have hlow0 := sum_ge_card_add_count (Finset.range p) f (by
    intro k hk
    dsimp [f]
    exact pm_fact_ge_one (iterate_odd m k hmodd))
  have hlow : p + (Finset.filter (fun k => 2 ≤ f k) (Finset.range p)).card ≤
      ∑ k ∈ Finset.range p, f k := by
    simpa using hlow0
  have hidx : i - 1 ∈ Finset.range p := by simp; omega
  have hspecial : 2 ≤ f (i - 1) := by
    dsimp [f]
    exact pred_of_min_valuation m p i hmne hmodd hmin hi hpred
  have hmem : i - 1 ∈ Finset.filter (fun k => 2 ≤ f k) (Finset.range p) := by
    simp [hidx, hspecial]
  have hcard : 1 ≤ (Finset.filter (fun k => 2 ≤ f k) (Finset.range p)).card :=
    Finset.card_pos.mpr ⟨i - 1, hmem⟩
  exact ⟨by simpa [f] using hlow, by simpa [f] using hcard⟩

lemma count_bound (m p i : ℕ) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ k : ℕ, m ≤ syracuseStep^[k] m)
    (hi : 0 < i) (hip : i ≤ p) (hpred : syracuseStep^[i] m = m) :
    (p + (Finset.filter (fun k => 2 ≤ (3 * syracuseStep^[k] m + 1).factorization 2)
          (Finset.range p)).card
        ≤ ∑ k ∈ Finset.range p, (3 * syracuseStep^[k] m + 1).factorization 2) ∧
    1 ≤ (Finset.filter (fun k => 2 ≤ (3 * syracuseStep^[k] m + 1).factorization 2)
          (Finset.range p)).card := by
  exact count_base m p i hmne hmodd hmin hi hip hpred

theorem solution (m p i : ℕ) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ k : ℕ, m ≤ syracuseStep^[k] m)
    (hi : 0 < i) (hip : i ≤ p) (hpred : syracuseStep^[i] m = m)
    (hmean : 306 * (∑ k ∈ Finset.range p, (3 * syracuseStep^[k] m + 1).factorization 2) < 485 * p) :
    306 * (Finset.filter (fun k => 2 ≤ (3 * syracuseStep^[k] m + 1).factorization 2)
          (Finset.range p)).card < 179 * p := by
  let K := ∑ k ∈ Finset.range p, (3 * syracuseStep^[k] m + 1).factorization 2
  let c := (Finset.filter (fun k => 2 ≤ (3 * syracuseStep^[k] m + 1).factorization 2)
          (Finset.range p)).card
  have hlow : p + c ≤ K := by
    have h := (count_bound m p i hmne hmodd hmin hi hip hpred).1
    simpa [K, c] using h
  have hmul : 306 * (p + c) ≤ 306 * K := Nat.mul_le_mul_left 306 hlow
  have hm' : 306 * K < 485 * p := by simpa [K] using hmean
  omega
