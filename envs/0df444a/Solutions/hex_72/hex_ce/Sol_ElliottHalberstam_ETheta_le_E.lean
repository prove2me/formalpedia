-- Prove2me | solution 1 for ElliottHalberstam.ETheta_le_E
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:16:57.386892+00:00
-- url     : https://prove2.me/submissions/a4ac6862-6a53-4fa5-86d2-010dd2e4d0a0

import Mathlib
import Definitions.hex_d8.hex_18.Def_EH_PartialSummation
import Theorems.hex_d0.hex_1b.Thm_ElliottHalberstam_abel_log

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

theorem fErr_one (q : ℕ) (a : ZMod q) : fErr q a 1 = 0 := by
  simp [fErr, Nat.not_prime_one]

theorem sum_fErr (N q : ℕ) (a : ZMod q) :
    ∑ m ∈ Ioc 0 N, fErr q a m =
      (primeCountingMod N q a : ℝ) - (Nat.primeCounting N : ℝ) / (q.totient : ℝ) := by
  simp only [fErr, sum_sub_distrib, ← sum_div, sum_boole]
  rw [primeCountingMod_eq, primeCounting_eq]

theorem sum_fErr_mul_log (N q : ℕ) (a : ZMod q) :
    ∑ m ∈ Ioc 0 N, fErr q a m * Real.log m =
      thetaMod N q a - Chebyshev.theta N / (q.totient : ℝ) := by
  simp only [fErr, sub_mul, div_mul_eq_mul_div, sum_sub_distrib, ← sum_div, ite_mul, one_mul,
    zero_mul, ← sum_filter]
  rw [thetaMod, Chebyshev.theta, Nat.floor_natCast]

theorem abs_primeCountingMod_sub_le {N q : ℕ} (hq : 1 ≤ q) (u : (ZMod q)ˣ) :
    |(primeCountingMod N q u : ℝ) - (Nat.primeCounting N : ℝ) / (q.totient : ℝ)| ≤ E N q := by
  have : NeZero q := ⟨by omega⟩
  exact le_ciSup (f := fun a : (ZMod q)ˣ ↦
    |(primeCountingMod N q a : ℝ) - (Nat.primeCounting N : ℝ) / (q.totient : ℝ)|)
    (Set.finite_range _).bddAbove u

theorem log_natCast_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log n :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < n))

theorem log_weight_nonneg {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log n := by
  rw [sub_nonneg]
  exact Real.log_le_log (by positivity) (by push_cast; linarith)

end ElliottHalberstam
end

open Finset Real ArithmeticFunction
open ElliottHalberstam
theorem solution {N q : ℕ} (hN : 2 ≤ N) (hq : 1 ≤ q) :
    ETheta N q ≤ Real.log N * E N q +
      ∑ n ∈ Ico 2 N, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log n) * E n q := by
  have : NeZero q := ⟨by omega⟩
  refine ciSup_le fun u ↦ ?_
  rw [← sum_fErr_mul_log, abel_log _ (fErr_one q u) hN]
  have hlogN := log_natCast_pos hN
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [sum_fErr, abs_mul, abs_of_pos hlogN, mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_primeCountingMod_sub_le hq u) hlogN.le
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn ↦ ?_)
    rw [mem_Ico] at hn
    rw [sum_fErr, abs_mul, abs_of_nonneg (log_weight_nonneg hn.1), mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_primeCountingMod_sub_le hq u) (log_weight_nonneg hn.1)
