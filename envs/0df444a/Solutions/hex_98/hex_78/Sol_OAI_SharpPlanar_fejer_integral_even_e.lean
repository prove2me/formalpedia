-- Prove2me | solution 1 for OAI.SharpPlanar.fejer_integral_even_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-05T20:42:27.296555+00:00
-- url     : https://prove2.me/submissions/9b3daa27-9aaf-4c4c-a57a-4ab85317a4bc

import Mathlib
import Definitions.hex_3c.hex_1c.Def_OAIQ098E018
import Theorems.hex_a4.hex_c9.Thm_OAI_SharpPlanar_fejer_weighted_orthogonal_e

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Quadrature
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

open Real Polynomial Finset MeasureTheory
open Polynomial.Chebyshev

namespace SharpPlanar

lemma fejer_integral_even_e_oai (k : ℕ) (hk : k ∈ Finset.Icc 1 127) :
    (∫ x, fejerPolynomial.eval x*(T ℝ (2*k)).eval x ∂measureT) =
      Real.pi/(1-(2*(k:ℝ))^2) := by
  have hk₀ : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  have hcast : (2*(k:ℤ)) ≠ 0 := by omega
  have he := fejer_weighted_orthogonal_e (2*k)
  push_cast at he
  rw [he]
  rw [integral_eval_T_real_measureT_of_ne_zero hcast]
  rw [Finset.sum_eq_single_of_mem k hk]
  · have hh := integral_T_real_mul_self_measureT_of_ne_zero (by omega : 2*k ≠ 0)
    push_cast at hh
    rw [hh]
    rw [show 1-(2*(k:ℝ))^2 = -(4*(k:ℝ)^2-1) by ring]
    simp only [div_neg]
    ring
  · intro a ha hne
    have hne' : 2*a ≠ 2*k := by omega
    have hh := integral_eval_T_real_mul_eval_T_real_measureT_of_ne hne'
    push_cast at hh
    rw [hh, mul_zero]

end SharpPlanar



open MeasureTheory Set
open scoped BigOperators


end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.fejer_integral_even_e_oai := @OAI.SharpPlanar.fejer_integral_even_e_oai
