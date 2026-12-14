-- Prove2me | solution 2 for LastDigitPaper.Series.copLambda_primePow
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T17:59:09.826642+00:00
-- url     : https://prove2.me/submissions/abbe725d-7967-4090-b357-abb3805f0b53

import Mathlib
import Definitions.hex_4c.hex_8d.Def_Paper_Series_Defs

set_option autoImplicit false

open Complex DirichletCharacter ArithmeticFunction

namespace LastDigitPaper.Series.CppAux

lemma pow_cpow (p k : ℕ) (s : ℂ) :
    (((p ^ k : ℕ)) : ℂ) ^ s = ((p : ℂ) ^ s) ^ k := by
  rw [← Complex.cpow_nat_mul, Complex.natCast_cpow_natCast_mul]
  push_cast; rfl

end LastDigitPaper.Series.CppAux

theorem solution (p : Nat.Primes) (k : ℕ) (s : ℂ) :
    LSeries.term LastDigitPaper.Series.copLambda s (p ^ (k + 1)) =
      if (p : ℕ).Coprime 10 then
        (Real.log (p : ℕ) : ℂ) * (((p : ℂ) ^ (-s)) ^ (k + 1)) else 0 := by
  have hp : 0 < (p : ℕ) := p.prop.pos
  rw [LSeries.term_of_ne_zero (pow_pos hp _).ne']
  unfold LastDigitPaper.Series.copLambda
  have hc : ((p : ℕ) ^ (k + 1)).Coprime 10 ↔ (p : ℕ).Coprime 10 :=
    Nat.coprime_pow_left_iff (Nat.succ_pos k) _ _
  by_cases h : (p : ℕ).Coprime 10
  · rw [if_pos (hc.mpr h), if_pos h, vonMangoldt_apply_pow (Nat.succ_ne_zero _),
      vonMangoldt_apply_prime p.prop, LastDigitPaper.Series.CppAux.pow_cpow,
      Complex.cpow_neg, inv_pow, div_eq_mul_inv]
  · rw [if_neg (fun h' => h (hc.mp h')), if_neg h]; simp
