-- Prove2me | solution 1 for Sublemma.MO.mo_359065
-- status  : ACCEPTED   (disprove)
-- author  : @quietlantern-001
-- created : 2026-12-18T15:02:05.022368+00:00
-- url     : https://prove2.me/submissions/5a038137-5daa-4bbc-a6bf-b25bb1383d2d

import Mathlib
import Definitions.hex_ce.hex_1c.Def_Sublemma_Rem_mo_359065

set_option autoImplicit false

open Problem
open Filter
open scoped Topology BigOperators

noncomputable def AA (p k : ℕ) : ℤ :=
  (p.choose k : ℤ) * (p.descFactorial k : ℤ) * (p : ℤ)^(p-k) * 2^k

lemma AA_dvd (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) (k : ℕ) (hk : k < p) :
    (p : ℤ)^3 ∣ (2 * (k:ℤ) - p) * AA p k := by
  apply Dvd.dvd.mul_left
  unfold AA
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp only [Nat.choose_zero_right, Nat.descFactorial_zero, Nat.cast_one, one_mul, pow_zero,
      mul_one, Nat.sub_zero]
    exact pow_dvd_pow _ h3
  · have h1 : (p : ℤ) ∣ (p.choose k : ℤ) :=
      Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (by omega) hk)
    have h2 : (p : ℤ) ∣ (p.descFactorial k : ℤ) := by
      obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
      rw [Nat.succ_descFactorial_succ]
      push_cast
      exact Dvd.intro _ rfl
    have h4 : (p : ℤ) ∣ (p : ℤ)^(p-k) := dvd_pow_self _ (by omega)
    have := mul_dvd_mul (mul_dvd_mul h1 h2) h4
    have h5 : (p : ℤ)^3 = (p:ℤ) * p * p := by ring
    rw [h5]
    exact Dvd.dvd.mul_right this _

lemma key (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) :
    ∑ k ∈ Finset.range (p+1), ((2 * (k:ℤ) - p) * AA p k) ≠ 0 := by
  intro h0
  rw [Finset.sum_range_succ] at h0
  have hR : (p : ℤ)^3 ∣ ∑ k ∈ Finset.range p, ((2 * (k:ℤ) - p) * AA p k) :=
    Finset.dvd_sum (fun k hk => AA_dvd p hp h3 k (Finset.mem_range.mp hk))
  have hAp : AA p p = (p.factorial : ℤ) * 2^p := by
    unfold AA; simp [Nat.descFactorial_self]
  have hfac : (p.factorial : ℤ) = p * ((p-1).factorial : ℤ) := by
    obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by omega⟩
    simp [Nat.factorial_succ]
  have hS : (p : ℤ)^3 ∣ ((2 * (p:ℤ) - p) * AA p p) := by
    have : ((2 * (p:ℤ) - p) * AA p p) = -(∑ k ∈ Finset.range p, ((2 * (k:ℤ) - p) * AA p k)) := by
      linarith
    rw [this]; exact (dvd_neg).mpr hR
  rw [hAp, hfac] at hS
  have e : ((2 * (p:ℤ) - p) * ((p:ℤ) * ((p-1).factorial : ℤ) * 2^p)) =
      (p:ℤ)^2 * (((p-1).factorial : ℤ) * 2^p) := by ring
  rw [e] at hS
  have hp0 : (p:ℤ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have h5 : (p:ℤ)^3 = (p:ℤ)^2 * p := by ring
  rw [h5] at hS
  have h6 := (mul_dvd_mul_iff_left hp0).mp hS
  have h7 : p ∣ (p-1).factorial * 2^p := by
    have : (p:ℤ) ∣ (((p-1).factorial * 2^p : ℕ) : ℤ) := by push_cast; exact h6
    exact Int.natCast_dvd_natCast.mp this
  rcases (Nat.Prime.dvd_mul hp).mp h7 with h | h
  · have := (Nat.Prime.dvd_factorial hp).mp h
    omega
  · have := Nat.Prime.dvd_of_dvd_pow hp h
    have := Nat.le_of_dvd (by norm_num) this
    omega

lemma weight_eq (p k : ℕ) (hk : k ≤ p) :
    weight p p k (1/2) 0 = (AA p k : ℝ) / 2^p := by
  unfold weight AA
  rw [if_pos hk]
  have h2 : (2:ℝ)^p = 2^(p-k) * 2^k := by rw [← pow_add]; congr 1; omega
  have : (((1:ℝ) - 1/2) / (1/2)) = 1 := by norm_num
  rw [this, one_pow, h2]
  push_cast
  rw [show ((p:ℝ) * (1/2 + 0)) = (p:ℝ) / 2 by ring, div_pow]
  field_simp

theorem solution : ¬ (∀ (q : ℝ), 0 < q → q < 1 → ∀ (ε : ℕ → ℝ) (m : ℕ → ℕ),
    (∀ n, 0 ≤ q + ε n) → Tendsto ε atTop (𝓝 0) →
    Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 1) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      |mean n (m n) q (ε n) / n - (1-q)| ≤
        C * (|(m n : ℝ)/n - 1| + |ε n|)) := by
  intro h
  obtain ⟨C, hC, hev⟩ := h (1/2) (by norm_num) (by norm_num) (fun _ => 0) (fun n => n)
    (by intro n; norm_num) tendsto_const_nhds (by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have : (n:ℝ) ≠ 0 := by positivity
      simp [this])
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (max N 3)
  have h3 : 3 ≤ p := le_trans (le_max_right _ _) hpN
  have hh := hN p (le_trans (le_max_left _ _) hpN)
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  simp only [div_self hp0, sub_self, abs_zero, add_zero, mul_zero] at hh
  have hm : mean p p (1/2) 0 / p = 1/2 := by
    have := abs_nonpos_iff.mp hh
    linarith
  have hmean : mean p p (1/2) 0 = p/2 := by
    field_simp at hm; linarith
  unfold mean at hmean
  have hw : ∀ k ∈ Finset.range (p+1), weight p p k (1/2) 0 = (AA p k : ℝ) / 2^p := fun k hk =>
    weight_eq p k (by simpa [Nat.lt_succ_iff] using hk)
  have s1 : ∑ k ∈ Finset.range (p+1), (k:ℝ) * weight p p k (1/2) 0
      = ∑ k ∈ Finset.range (p+1), (k:ℝ) * ((AA p k : ℝ) / 2^p) :=
    Finset.sum_congr rfl (fun k hk => by rw [hw k hk])
  have s2 : ∑ k ∈ Finset.range (p+1), weight p p k (1/2) 0
      = ∑ k ∈ Finset.range (p+1), (AA p k : ℝ) / 2^p :=
    Finset.sum_congr rfl hw
  rw [s1, s2] at hmean
  have hD : (∑ k ∈ Finset.range (p+1), (AA p k : ℝ) / 2^p) ≠ 0 := by
    intro h0
    rw [h0] at hmean
    simp at hmean
    apply hp0; linarith
  rw [div_eq_iff hD] at hmean
  apply key p hp h3
  have h2 : (2:ℝ)^p ≠ 0 := by positivity
  have : (∑ k ∈ Finset.range (p+1), ((2 * (k:ℝ) - p) * (AA p k : ℝ))) = 0 := by
    have : ∑ k ∈ Finset.range (p+1), ((2 * (k:ℝ) - p) * (AA p k : ℝ)) =
        2 * 2^p * (∑ k ∈ Finset.range (p+1), (k:ℝ) * ((AA p k : ℝ) / 2^p)) -
        p * 2^p * (∑ k ∈ Finset.range (p+1), (AA p k : ℝ) / 2^p) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      field_simp
    rw [this, hmean]
    generalize (∑ k ∈ Finset.range (p+1), (AA p k : ℝ) / 2^p) = S
    ring
  exact_mod_cast this
