-- Prove2me | solution 1 for ThreePrimes.one_le_prod_one_add_sF
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:23:53.851825+00:00
-- url     : https://prove2.me/submissions/149a3871-9977-4494-bf1f-d8713131f532

import Mathlib
import Definitions.hex_cf.hex_7f.Def_EH_Basic
import Definitions.hex_c3.hex_6c.Def_TP_ThreePrimes_SingularSeries
import Theorems.hex_28.hex_6a.Thm_ThreePrimes_sF_prime
import Theorems.hex_a3.hex_a3.Thm_ThreePrimes_prod_one_sub_inv_sq

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ThreePrimes
theorem solution {N : ℕ} (hN : Odd N) {P : ℕ} (hP : 2 ≤ P) :
    1 ≤ ∏ p ∈ primesLE P, (1 + sF N p) := by
  have h2 : 2 ∈ primesLE P := mem_filter.2 ⟨mem_Icc.2 ⟨by norm_num, hP⟩, Nat.prime_two⟩
  rw [← insert_erase h2, prod_insert (notMem_erase 2 _)]
  have hf2 : 1 + sF N 2 = 2 := by
    rw [sF_prime Nat.prime_two]
    have : ¬ 2 ∣ N := by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd]
    simp [this]; norm_num
  rw [hf2]
  set E := (primesLE P).erase 2
  have hE : ∀ p ∈ E, p.Prime ∧ 3 ≤ p ∧ p ≤ P := by
    intro p hp
    obtain ⟨hne, hp⟩ := mem_erase.1 hp
    simp only [primesLE, mem_filter, mem_Icc] at hp
    exact ⟨hp.2, by have := hp.2.two_le; omega, hp.1.2⟩
  -- each factor is at least `1 − 1/(p−1)²`
  have hfac : ∀ p ∈ E, 1 - 1 / (((p - 1 : ℕ) : ℝ)) ^ 2 ≤ 1 + sF N p := by
    intro p hp
    obtain ⟨hpp, hp3, -⟩ := hE p hp
    have hc : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [hc, sF_prime hpp]
    have hp3' : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    split_ifs
    · rw [show (1 - (p : ℝ)) / ((p : ℝ) - 1) ^ 3 = -(1 / ((p : ℝ) - 1) ^ 2) by
        field_simp; ring]
      linarith
    · have : 0 ≤ (1 - (0 : ℝ)) / ((p : ℝ) - 1) ^ 3 := by positivity
      have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      linarith
  have hnn : ∀ p ∈ E, 0 ≤ 1 - 1 / (((p - 1 : ℕ) : ℝ)) ^ 2 := by
    intro p hp
    obtain ⟨_, hp3, -⟩ := hE p hp
    have : (2 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ p - 1 by omega)
    rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith
  have hinj : Set.InjOn (fun p : ℕ ↦ p - 1) E := by
    intro a ha b hb h
    have := (hE a ha).2.1; have := (hE b hb).2.1
    simp only at h; omega
  have hsub : E.image (fun p : ℕ ↦ p - 1) ⊆ Icc 2 P := by
    intro m hm
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hm
    obtain ⟨_, hp3, hpP⟩ := hE p hp
    exact mem_Icc.2 ⟨by omega, by omega⟩
  have hIcc : ∀ m ∈ Icc 2 P, 0 ≤ 1 - 1 / (m : ℝ) ^ 2 := by
    intro m hm
    have : (2 : ℝ) ≤ m := by exact_mod_cast (mem_Icc.1 hm).1
    rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith
  have hlow : ∏ m ∈ Icc 2 P, (1 - 1 / (m : ℝ) ^ 2) ≤ ∏ p ∈ E, (1 + sF N p) := by
    calc ∏ m ∈ Icc 2 P, (1 - 1 / (m : ℝ) ^ 2)
        ≤ ∏ m ∈ E.image (fun p : ℕ ↦ p - 1), (1 - 1 / (m : ℝ) ^ 2) :=
          prod_le_prod_of_subset_of_le_one hsub hIcc fun m _ _ ↦ by
            have : 0 ≤ 1 / (m : ℝ) ^ 2 := by positivity
            linarith
      _ = ∏ p ∈ E, (1 - 1 / (((p - 1 : ℕ) : ℝ)) ^ 2) := prod_image hinj
      _ ≤ ∏ p ∈ E, (1 + sF N p) := prod_le_prod hnn hfac
  rw [prod_one_sub_inv_sq P (by omega)] at hlow
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have : (1 : ℝ) / 2 ≤ (P + 1) / (2 * P) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  linarith
