-- Prove2me | solution 1 for Erdos488.not_statement
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:43:47.149054+00:00
-- url     : https://prove2.me/submissions/664a59a0-b9d8-4c1b-85d8-c0ecd9368ae1

import Mathlib
import Definitions.hex_0a.hex_e2.Def_E488_Main
import Theorems.hex_03.hex_8e.Thm_Erdos488_card_B_le_n
import Theorems.hex_28.hex_40.Thm_Erdos488_card_B_le_m_ge
import Theorems.hex_d8.hex_c2.Thm_Erdos488_exists_good_T

section
open Finset Filter Topology

open scoped Classical

namespace Erdos488

lemma pos_of_mem_S {u : ℕ} (hu : u ∈ S) : 0 < u :=
  Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hu)

lemma two_pow_mem_S (i : ℕ) : 2 ^ i ∈ S := by
  rw [Nat.mem_smoothNumbers']
  intro p hp hpi
  rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hpi)]
  norm_num

end Erdos488
end

section
open Finset

open scoped Classical

namespace Erdos488

lemma Pr_pos : 0 < Pr := prod_pos fun _ hp => (Nat.mem_primesBelow.1 hp).2.pos

section window

variable (T : ℕ)

lemma lt_mval {U : Finset ℕ} (hU : ∀ u ∈ U, u ∈ S) : 67 * T - 1 < mval T U := by
  have h1 : 0 < ∏ u ∈ U, u := prod_pos fun u hu => pos_of_mem_S (hU u hu)
  have h2 := Pr_pos
  unfold mval
  nlinarith [Nat.mul_le_mul (Nat.mul_le_mul_left (67 * T - 1 + 1) h2) h1]

end window

end Erdos488
end

open Finset
open scoped Classical
open Erdos488
theorem solution : ¬ Statement := by
  intro h
  obtain ⟨T, Z, hT, hgood⟩ := exists_good_T
  set U : Finset ℕ := {u ∈ Ioc T Z | u ∈ S} with hUdef
  have hU : ∀ u ∈ U, u ∈ S ∧ T < u := by
    intro u hu
    simp only [U, mem_filter, mem_Ioc] at hu
    exact ⟨hu.2, hu.1.1⟩
  set A := Aset T
  set n := 67 * T - 1
  set m := mval T U
  have hAmem : ∀ a ∈ A, T < a ∧ a ≤ n ∧ a ∈ S := by
    intro a ha
    simp only [A, Aset, mem_filter, mem_Ioc] at ha
    exact ⟨ha.1.1, ha.1.2, ha.2⟩
  have hAne : A.Nonempty := by
    refine ⟨2 ^ (Nat.log 2 T + 1), ?_⟩
    have h1 : T < 2 ^ (Nat.log 2 T + 1) := Nat.lt_pow_succ_log_self (by norm_num) T
    have h2 : 2 ^ Nat.log 2 T ≤ T := Nat.pow_log_le_self 2 (by omega)
    simp only [A, Aset, mem_filter, mem_Ioc]
    refine ⟨⟨h1, ?_⟩, two_pow_mem_S _⟩
    rw [pow_succ]
    omega
  have h0 : 0 ∉ A := fun h => by have := hAmem 0 h; omega
  have h1 : 1 ∉ A := fun h => by have := hAmem 1 h; omega
  have hmax : A.max ≤ (n : WithBot ℕ) :=
    Finset.max_le fun a ha => WithBot.coe_le_coe.2 (hAmem a ha).2.1
  have hmn : n < m := lt_mval T fun u hu => (hU u hu).1
  have key := h A hAne h0 h1 n m hmn hmax
  replace key : (#{k ∈ Icc 1 m | k ∈ Bset A} : ℚ) / m < 2 * #{k ∈ Icc 1 n | k ∈ Bset A} / n := by
    convert key using 5 <;> simp [Bset]
  rw [card_B_le_n T hT] at key
  have keyR := (Rat.cast_lt (K := ℝ)).2 key
  push_cast at keyR
  -- the two sides in ℝ
  have hn : (n : ℝ) = 67 * T - 1 := by
    simp only [n]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hnpos : (0 : ℝ) < n := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlow := card_B_le_m_ge T hT hU
  have hF : F T Z = ∑ u ∈ U, (1 / (u : ℝ)) := rfl
  have hA : 2 * (#A : ℝ) / n ≤ W * F T Z := by
    rw [div_le_iff₀ hnpos, hn]; linarith
  have hB : W * F T Z ≤ (#{k ∈ Icc 1 m | k ∈ Bset A} : ℝ) / m := by
    rw [le_div_iff₀ hmpos, hF]; linarith
  linarith
