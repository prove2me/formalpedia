-- Prove2me | solution 2 for AlpoegeClaudeRH.EveryCharacter_below_record
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-28T17:54:50.255081+00:00
-- url     : https://prove2.me/submissions/cfefb2cf-0378-4fc5-a438-661417eb6780

import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Theorems.hex_04.hex_69.Thm_GRH_primitive_nonprincipal_LFunction_nonzero_below_record
import Theorems.hex_df.hex_d6.Thm_AlpoGeChallenge_LFunction_eq_zero_re_of_isPrimitive

set_option autoImplicit false

namespace AlpoegeClaudeRH_Sol

open DirichletCharacter Complex

private lemma euler_factor_ne_zero {M : ℕ} (χ : DirichletCharacter ℂ M) {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 0 < s.re) : (1 : ℂ) - χ p * (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : χ p * (p : ℂ) ^ (-s) = 1 := by linear_combination -h
  have hlt : ‖χ p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos]
    have hχ : ‖χ (p : ZMod M)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have hpow : (p : ℝ) ^ (-s).re < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by simp; linarith)
    calc ‖χ (p : ZMod M)‖ * (p : ℝ) ^ (-s).re ≤ 1 * (p : ℝ) ^ (-s).re := by gcongr
      _ < 1 := by simpa using hpow
  rw [h1, norm_one] at hlt
  exact lt_irrefl _ hlt

end AlpoegeClaudeRH_Sol

theorem solution
    (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ)
    (hs : 1 / 2 < s.re) (_h : χ ≠ 1 ∨ s ≠ 1)
    (hcap : s.re ≤ 0.8749570698) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  have hs1 : s ≠ 1 := by
    intro heq
    rw [heq] at hcap
    norm_num at hcap
  have hlt1 : s.re < 1 := lt_of_le_of_lt hcap (by norm_num)
  have hspos : 0 < s.re := lt_trans (by norm_num) hs
  have hc0 : χ.conductor ≠ 0 := fun h0 =>
    (NeZero.ne N) (Nat.eq_zero_of_zero_dvd (h0 ▸ χ.conductor_dvd_level))
  have : NeZero χ.conductor := ⟨hc0⟩
  have hfac := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter
    (s := s) (Or.inr hs1)
  rw [DirichletCharacter.changeLevel_primitiveCharacter] at hfac
  rw [hfac]
  refine mul_ne_zero ?_ ?_
  · by_cases htriv : χ.primitiveCharacter = 1
    · intro hzero
      have hre := AlpoGeChallenge.LFunction_eq_zero_re_of_isPrimitive
        χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive s hspos hlt1 hzero
      linarith
    · exact GRH.primitive_nonprincipal_LFunction_nonzero_below_record
        χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive htriv s hs hcap
  · exact Finset.prod_ne_zero_iff.mpr fun p hp =>
      AlpoegeClaudeRH_Sol.euler_factor_ne_zero _ (Nat.prime_of_mem_primeFactors hp) hspos
