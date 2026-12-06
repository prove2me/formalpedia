-- Prove2me | solution 1 for ssc_d1_cauchy_identity
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:34.013057+00:00
-- url     : https://prove2.me/submissions/24bd64e5-8bb6-4d7a-b244-99596a589b4b

import Definitions.hex_3c.hex_0b.Def_SscDeformation
import Mathlib.Algebra.Polynomial.Eval.SMul


theorem solution (S : Finset ℤ) (origin : 0 ∈ S) (δ : ℤ) :
    (Ssc.D1.cauchyWeight S δ).eval 0 = if δ = 0 then 1 else 0 := by
  have denom : (Ssc.D1.numerator S 0).eval 0 ≠ 0 := by
    simp only [Ssc.D1.numerator, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, zero_sub]
    apply Finset.prod_ne_zero_iff.mpr
    intro u hu
    have h := (Finset.mem_erase.mp hu).1
    exact neg_ne_zero.mpr (by exact_mod_cast h)
  by_cases d : δ = 0
  · simp [Ssc.D1.cauchyWeight, d, denom]
  · have zero : (Ssc.D1.numerator S δ).eval 0 = 0 := by
      simp only [Ssc.D1.numerator, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, zero_sub]
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm d,origin⟩)
      norm_num
    simp [Ssc.D1.cauchyWeight, d, zero]
