-- Prove2me | solution 1 for ssc_d1_carryless_factor_test
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:57:42.502547+00:00
-- url     : https://prove2.me/submissions/122be667-849a-44fc-ad64-a4d00f02f5ea

import Definitions.hex_81.hex_ad.Def_SscBinaryPolynomials
import Theorems.hex_39.hex_74.Thm_ssc_d1_word_polynomial
import Theorems.hex_c4.hex_a8.Thm_ssc_d1_binary_factor_match
import Mathlib.Algebra.CharP.Two

open Ssc.D1 Ssc.D1.BinaryPolynomial

private theorem encoded {n} (w : Fin n→Bool) :
    polynomial (List.ofFn w++[true])=wordPolynomial (R:=ZMod 2) w := by
  ext i
  exact (BinaryPolynomial.coeff _ _).trans ((completeDigit w i).trans ((ssc_d1_word_polynomial (R:=ZMod 2) w).2.2 _).symm)

/-- The bit-string test performed by the machine is the mathematical monic factor test. -/
theorem solution {l r n} (split : l+r=n) (v : Fin l→Bool) (u : Fin r→Bool) (w : Fin n→Bool) :
    testProduct (List.ofFn v) (List.ofFn u) (List.ofFn w)=factorMatch v u w := by
  apply Bool.eq_iff_iff.mpr
  rw [testProduct,Bool.not_eq_true',zeroIff,interpretAdd,interpretProduct,encoded,encoded,encoded,
    CharTwo.add_eq_zero,ssc_d1_binary_factor_match split]
  exact eq_comm
