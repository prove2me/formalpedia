-- Prove2me | solution 1 for ElliottHalberstam.E_le_trivial
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:23:34.466549+00:00
-- url     : https://prove2.me/submissions/ab0d0a69-6fb4-494e-bdf8-17ef6fab0127

import Mathlib
import Definitions.hex_2f.hex_12.Def_EH_ThetaFormMore
import Definitions.hex_d8.hex_18.Def_EH_PartialSummation
import Theorems.hex_c5.hex_9b.Thm_ElliottHalberstam_card_class_le

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

theorem primeCountingMod_eq (N q : ℕ) (a : ZMod q) :
    primeCountingMod N q a = #{m ∈ Ioc 0 N | ((m : ℕ) : ZMod q) = a ∧ m.Prime} := by
  rw [primeCountingMod]
  congr 1
  ext m
  simp only [mem_filter, Nat.mem_primesLE, mem_Ioc]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h2.pos, h1⟩, h3, h2⟩, fun ⟨⟨_, h1⟩, h3, h2⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩

theorem primeCounting_eq (N : ℕ) : Nat.primeCounting N = #{m ∈ Ioc 0 N | m.Prime} := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  congr 1
  ext m
  simp only [mem_filter, Nat.mem_primesLE, mem_Ioc]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h2.pos, h1⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩⟩

end ElliottHalberstam
end

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

theorem card_class_le_real (n : ℕ) {q : ℕ} (a : ZMod q) :
    (#{m ∈ Ioc 0 n | ((m : ℕ) : ZMod q) = a} : ℝ) ≤ (n : ℝ) / q + 1 := by
  have h : (#{m ∈ Ioc 0 n | ((m : ℕ) : ZMod q) = a} : ℝ) ≤ ((n / q : ℕ) : ℝ) + 1 := by
    exact_mod_cast card_class_le n a
  exact h.trans (by gcongr; exact Nat.cast_div_le)

end ElliottHalberstam
end

open Finset Real ArithmeticFunction
open ElliottHalberstam
theorem solution (n : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    E n q ≤ 1 * ((n : ℝ) / q + 1) + 2 * n * ((q.totient : ℝ))⁻¹ := by
  have : NeZero q := ⟨by omega⟩
  refine ciSup_le fun u ↦ ?_
  have h1 : (primeCountingMod n q u : ℝ) ≤ (n : ℝ) / q + 1 := by
    refine le_trans ?_ (card_class_le_real n (u : ZMod q))
    rw [primeCountingMod_eq]
    refine Nat.cast_le.2 (card_le_card fun p hp ↦ ?_)
    rw [mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩
  have h2 : (Nat.primeCounting n : ℝ) ≤ n := by
    rw [primeCounting_eq]
    have : #{m ∈ Ioc 0 n | m.Prime} ≤ n := by simpa using card_filter_le (Ioc 0 n) Nat.Prime
    exact_mod_cast this
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hinv : 0 ≤ ((q.totient : ℝ))⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have h3 : 0 ≤ (Nat.primeCounting n : ℝ) / (q.totient : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc |(primeCountingMod n q u : ℝ) - (Nat.primeCounting n : ℝ) / (q.totient : ℝ)|
      ≤ |(primeCountingMod n q u : ℝ)| + |(Nat.primeCounting n : ℝ) / (q.totient : ℝ)| :=
        abs_sub _ _
    _ = (primeCountingMod n q u : ℝ) + (Nat.primeCounting n : ℝ) * ((q.totient : ℝ))⁻¹ := by
        rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg h3, div_eq_mul_inv]
    _ ≤ 1 * ((n : ℝ) / q + 1) + 2 * n * ((q.totient : ℝ))⁻¹ := by
        rw [one_mul]
        refine add_le_add h1 (mul_le_mul_of_nonneg_right ?_ hinv)
        linarith
