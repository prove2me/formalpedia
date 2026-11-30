-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.cosineReciprocalFrequencySeparatesZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:57:57.433569+00:00
-- url     : https://prove2.me/submissions/89956b6c-f244-40cd-bcad-1b1242048f74

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
open scoped NNReal
set_option autoImplicit false
theorem solution (x : Real)
    (h : ∀ n : Nat, Real.cos ((1 / ((n : Real)+1))*x) = 1) :
    x = 0 := by
  by_contra hx
  obtain ⟨n,hn⟩ := exists_nat_gt (|x|/(2*Real.pi))
  have hp : 0 < 2*Real.pi := by positivity
  have hn' : 0 < (n : Real)+1 := by positivity
  have hlt : |x| < (2*Real.pi)*((n : Real)+1) := by
    have hh := (div_lt_iff₀ hp).mp hn
    nlinarith
  have hsmall : |(1 / ((n : Real)+1))*x| < 2*Real.pi := by
    rw [show (1 / ((n : Real)+1))*x = x/((n : Real)+1) by ring,
      abs_div,abs_of_pos hn']
    apply (div_lt_iff₀ hn').mpr
    simpa [mul_comm] using hlt
  obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp (h n)
  have hk0 : k ≠ 0 := by
    intro he
    subst k
    simp only [Int.cast_zero,zero_mul] at hk
    have hq : (1 / ((n : Real)+1)) ≠ 0 := by positivity
    exact hx ((mul_eq_zero.mp hk.symm).resolve_left hq)
  have habs : (1 : Real) ≤ |(k : Real)| := by
    exact_mod_cast Int.one_le_abs hk0
  rw [← hk,abs_mul,abs_of_pos hp] at hsmall
  nlinarith
