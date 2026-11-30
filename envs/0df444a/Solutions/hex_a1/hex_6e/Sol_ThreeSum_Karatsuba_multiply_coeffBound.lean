-- Prove2me | solution 1 for ThreeSum.Karatsuba.multiply_coeffBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T08:00:51.997092+00:00
-- url     : https://prove2.me/submissions/7a8bd345-1630-4f22-88e9-27d4615b0f39

import Definitions.hex_31.hex_b5.Def_Submission_ThreeSum_Karatsuba
import Mathlib.Data.List.GetD
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_7e.hex_5a.Def_Submission_ThreeSum_KaratsubaBounds
import Theorems.hex_4d.hex_f7.Thm_ThreeSum_Karatsuba_asPolynomial_coeff
import Definitions.hex_f7.hex_73.Def_WeightedCache3SUM_Alias_fb87d121ace1c0e2
import Theorems.hex_6e.hex_a8.Thm_ThreeSum_Karatsuba_asPolynomial_minus
import Theorems.hex_6f.hex_17.Thm_ThreeSum_Karatsuba_asPolynomial_negate
import Theorems.hex_01.hex_44.Thm_ThreeSum_Karatsuba_asPolynomial_plus
import Theorems.hex_23.hex_78.Thm_ThreeSum_Karatsuba_asPolynomial_shift
import Theorems.hex_40.hex_fc.Thm_ThreeSum_Karatsuba_length_minus
import Theorems.hex_d7.hex_80.Thm_ThreeSum_Karatsuba_length_negate
import Theorems.hex_ef.hex_4f.Thm_ThreeSum_Karatsuba_length_plus
import Theorems.hex_ec.hex_24.Thm_ThreeSum_Karatsuba_length_shift
import Theorems.hex_86.hex_16.Thm_ThreeSum_Karatsuba_multiply_correct
attribute [local simp] ThreeSum.Karatsuba.asPolynomial_minus
attribute [local simp] ThreeSum.Karatsuba.asPolynomial_negate
attribute [local simp] ThreeSum.Karatsuba.asPolynomial_plus
attribute [local simp] ThreeSum.Karatsuba.asPolynomial_shift
attribute [local simp] ThreeSum.Karatsuba.length_minus
attribute [local simp] ThreeSum.Karatsuba.length_negate
attribute [local simp] ThreeSum.Karatsuba.length_plus
attribute [local simp] ThreeSum.Karatsuba.length_shift


attribute [local simp] ThreeSum.Karatsuba.asPolynomial_coeff

set_option autoImplicit false
open ThreeSum ThreeSum.Karatsuba
open Polynomial
open scoped BigOperators
namespace ThreeSum.Karatsuba
theorem _root_.solution {as bs : List ℤ} {k : ℕ} {U : ℤ}
    (ha : as.length ≤ 2 ^ k) (hb : bs.length ≤ 2 ^ k)
    (hA : CoeffBound as U) (hB : CoeffBound bs U) :
    CoeffBound (multiply k as bs) (2 * (2 ^ k : ℕ) * U ^ 2) := by
  intro j
  rw [← asPolynomial_coeff, multiply_correct k as bs ha hb]
  exact product_coeff_bound ha hb hA hB j
end ThreeSum.Karatsuba
