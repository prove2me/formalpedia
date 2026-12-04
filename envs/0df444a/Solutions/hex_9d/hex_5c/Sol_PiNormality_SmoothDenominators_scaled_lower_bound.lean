-- Prove2me | solution 1 for PiNormality.SmoothDenominators.scaled_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:41:19.88375+00:00
-- url     : https://prove2.me/submissions/73c70fd3-4bb3-4699-b846-36da309b944d

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Theorems.hex_b2.hex_c5.Thm_PiNormality_SmoothDenominators_generated_lower_bound
open Filter

namespace PiNormality.SmoothDenominators





theorem generated_pow {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) (n : ℕ) : Generated S (i^n) := by
  refine ⟨fun j => if j=i then n else 0, ?_⟩
  rw [Finset.prod_eq_single i]
  · simp
  · intro j hj hji
    simp [hji]
  · exact (fun hn => (hn hi).elim)

theorem generated_mul {S : Finset ℕ} {q r : ℕ} (hq : Generated S q) (hr : Generated S r) :
    Generated S (q*r) := by
  obtain ⟨e,rfl⟩ := hq
  obtain ⟨f,rfl⟩ := hr
  exact ⟨fun i => e i + f i, by simp [pow_add, Finset.prod_mul_distrib]⟩







end PiNormality.SmoothDenominators
open Filter
open scoped Topology BigOperators
open PiNormality PiPower
open PiNormality.SmoothDenominators
open PiNormality.SmoothDenominators
theorem solution (powerBound : ∀ b ≥ 2, RestrictedComparison.PowerDenominatorLowerBound b)
    {b c : ℕ} (hb : 2 ≤ b) (hc : 0 < c) {v : ℝ} (hv : 1 < v) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℤ,
      (b:ℝ) ^ (-v * n) < |Real.pi - (p:ℝ)/((c:ℝ)*(b:ℝ)^n)| := by
  let S : Finset ℕ := {b, max c 2}
  have hS : ∀ i ∈ S, 2 ≤ i := by simp [S, hb]
  have hgen (n : ℕ) : Generated S (c*b^n) := by
    have hb' := generated_pow (show b ∈ S by simp [S]) n
    by_cases h : 2 ≤ c
    · have hc' := generated_pow (show c ∈ S by simp [S,max_eq_left h]) 1
      exact generated_mul (by simpa using hc') hb'
    · have hc' : c = 1 := by omega
      simpa [hc'] using hb'
  let w := (1+v)/2
  have hw : 1 < w := by dsimp [w]; linarith
  have hvw : 0 < v-w := by dsimp [w]; linarith
  have hbR : 1 < (b:ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hlb : 0 < Real.log (b:ℝ) := Real.log_pos hbR
  have hcR : 0 < (c:ℝ) := by exact_mod_cast hc
  obtain ⟨Q,hQ⟩ := Filter.eventually_atTop.mp (generated_lower_bound powerBound hS hw)
  obtain ⟨T,hT⟩ := exists_nat_gt ((w*Real.log (c:ℝ))/((v-w)*Real.log (b:ℝ)))
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop Q] with n hn hq
  intro p
  have hn' (i : ℕ) : i ≤ b^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ]
      have hle := Nat.mul_le_mul_left (b^i) hb
      have hpos := Nat.one_le_pow i b (by omega : 0 < b)
      omega
  have hle : Q ≤ c*b^n := hq.trans ((hn' n).trans (by simpa using Nat.mul_le_mul_right (b^n) hc))
  have hlow := hQ _ hle (hgen n) p
  simp only [Nat.cast_mul, Nat.cast_pow] at hlow
  apply lt_of_le_of_lt _ hlow
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hbR),
    Real.rpow_def_of_pos (mul_pos hcR (pow_pos (zero_lt_one.trans hbR) _)),
    Real.log_mul hcR.ne' (pow_pos (zero_lt_one.trans hbR) _).ne', Real.log_pow, Real.exp_le_exp]
  have hh := (div_lt_iff₀ (mul_pos hvw hlb)).mp
    (hT.trans_le (show (T:ℝ) ≤ n by exact_mod_cast hn))
  linarith
