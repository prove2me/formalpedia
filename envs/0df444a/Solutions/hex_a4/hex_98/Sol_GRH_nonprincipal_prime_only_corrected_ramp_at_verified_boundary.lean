-- Prove2me | solution 1 for GRH.nonprincipal_prime_only_corrected_ramp_at_verified_boundary
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T05:11:37.170572+00:00
-- url     : https://prove2.me/submissions/71d868d0-801a-4b99-b4fb-7b25366ec58e

import Theorems.hex_3a.hex_8f.Thm_TowardsGRH_LW56e2_b83dbbd_dirichlet_zero_free_bound
import Theorems.hex_5f.hex_d5.Thm_GRH_nonprincipal_corrected_prime_ramp_abs_le_of_zero_bound
import Theorems.hex_92.hex_2c.Thm_GRH_prime_only_corrected_ramp_sqrt_error
import Mathlib
open Finset ArithmeticFunction

theorem solution (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1) :
    let f := fun i : ℕ => (if i.Prime then Real.log i else 0)*(χ (i:ZMod q)).re
    let d := (deriv χ.LFunction 1 / χ.LFunction 1).re +
      ∑' i : ℕ, (if i.Prime then 0 else vonMangoldt i)*(χ (i:ZMod q)).re/i
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, 2 ≤ k →
      |(∑ i ∈ range (k+1), f i * max ((k:ℝ)/i-1) 0) + (k:ℝ)*d| ≤
        B*(k:ℝ)^(0.8749570698:ℝ) := by
  let r : ℝ := 0.8749570698
  let b := fun i : ℕ => (χ (i:ZMod q)).re
  let c := (deriv χ.LFunction 1 / χ.LFunction 1).re
  have hz : ∀ z : ℂ, χ.LFunction z = 0 → z.re ≤ r := by
    intro z hz
    by_contra! h
    exact TowardsGRH_LW56e2_b83dbbd.dirichlet_zero_free_bound χ h (fun p => hn p.1) hz
  obtain ⟨C,hC,hR⟩ := GRH.nonprincipal_corrected_prime_ramp_abs_le_of_zero_bound χ hn r
    (by norm_num [r]) (by norm_num [r]) hz
  obtain ⟨E,hE,hP⟩ := GRH.prime_only_corrected_ramp_sqrt_error
  have hb (i : ℕ) : |b i| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
  refine ⟨C+E,add_nonneg hC hE,?_⟩
  intro k hk
  have hk1 : 1 ≤ k := by omega
  have full := hR (k:ℝ) (by exact_mod_cast (show 1 < k by omega))
  simp only [Nat.floor_natCast] at full
  have comp := (hP b hb).2 k hk1 c
  have eqp : (∑ i ∈ range (k+1) with i.Prime, vonMangoldt i*b i*max ((k:ℝ)/i-1) 0) =
      ∑ i ∈ range (k+1), ((if i.Prime then Real.log i else 0)*b i)*max ((k:ℝ)/i-1) 0 := by
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : i.Prime
    · simp [h,vonMangoldt_apply_prime h]
    · simp [h]
  rw [eqp] at comp
  have sq : Real.sqrt (k:ℝ) ≤ (k:ℝ)^r := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) (by norm_num [r])
  let F := (∑ i ∈ range (k+1), vonMangoldt i*b i*max ((k:ℝ)/i-1) 0) + (k:ℝ)*c
  let P := (∑ i ∈ range (k+1), ((if i.Prime then Real.log i else 0)*b i)*max ((k:ℝ)/i-1) 0) +
      (k:ℝ)*(c + ∑' i : ℕ, (if i.Prime then 0 else vonMangoldt i)*b i/i)
  change |F| ≤ C*(k:ℝ)^r at full
  change |F-P| ≤ E*Real.sqrt (k:ℝ) at comp
  change |P| ≤ (C+E)*(k:ℝ)^r
  calc
    |P| = |F-(F-P)| := by ring_nf
    _ ≤ |F|+|F-P| := abs_sub _ _
    _ ≤ C*(k:ℝ)^r+E*(k:ℝ)^r :=
      add_le_add full (comp.trans (mul_le_mul_of_nonneg_left sq hE))
    _ = _ := by ring
