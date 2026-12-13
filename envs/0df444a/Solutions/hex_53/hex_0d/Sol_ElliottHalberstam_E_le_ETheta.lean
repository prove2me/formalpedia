-- Prove2me | solution 1 for ElliottHalberstam.E_le_ETheta
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:16:26.170903+00:00
-- url     : https://prove2.me/submissions/a65557c0-5979-400c-99ab-dae6a04eccab

import Mathlib
import Definitions.hex_d8.hex_18.Def_EH_PartialSummation
import Theorems.hex_f1.hex_90.Thm_ElliottHalberstam_abel_count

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

theorem abs_thetaMod_sub_le {N q : ℕ} (hq : 1 ≤ q) (u : (ZMod q)ˣ) :
    |thetaMod N q u - Chebyshev.theta N / (q.totient : ℝ)| ≤ ETheta N q := by
  have : NeZero q := ⟨by omega⟩
  exact le_ciSup (f := fun a : (ZMod q)ˣ ↦
    |thetaMod N q a - Chebyshev.theta N / (q.totient : ℝ)|) (Set.finite_range _).bddAbove u

theorem log_natCast_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log n :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < n))

theorem invLog_weight_nonneg {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ 1 / Real.log n - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
  have h1 := log_natCast_pos hn
  have h2 : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by push_cast; linarith)
  rw [sub_nonneg]
  exact one_div_le_one_div_of_le h1 h2

end ElliottHalberstam
end

open Finset Real ArithmeticFunction
open ElliottHalberstam
theorem solution {N q : ℕ} (hN : 2 ≤ N) (hq : 1 ≤ q) :
    E N q ≤ 1 / Real.log N * ETheta N q +
      ∑ n ∈ Ico 2 N, (1 / Real.log n - 1 / Real.log ((n + 1 : ℕ) : ℝ)) * ETheta n q := by
  have : NeZero q := ⟨by omega⟩
  refine ciSup_le fun u ↦ ?_
  rw [← sum_fErr, abel_count _ (fErr_one q u) hN]
  have hlogN := log_natCast_pos hN
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [sum_fErr_mul_log, abs_div, abs_of_pos hlogN, div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_thetaMod_sub_le hq u) (by positivity)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn ↦ ?_)
    rw [mem_Ico] at hn
    rw [sum_fErr_mul_log, abs_mul, abs_of_nonneg (invLog_weight_nonneg hn.1), mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_thetaMod_sub_le hq u) (invLog_weight_nonneg hn.1)
