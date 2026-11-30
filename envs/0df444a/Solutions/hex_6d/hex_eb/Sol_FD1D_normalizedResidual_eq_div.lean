-- Prove2me | solution 1 for FD1D.normalizedResidual_eq_div
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:16:21.805056+00:00
-- url     : https://prove2.me/submissions/9c95fc8b-b235-477b-8830-9a3c24b5722a

import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
import Theorems.hex_fa.hex_40.Thm_FD1D_normalizedResidual_mul_denominator

set_option autoImplicit true
open FD1D
noncomputable section
namespace FD1D
theorem _root_.solution
    {s r v : ℝ}
    (hs1 : s + 1 ≠ 0) (hs2 : s + 2 ≠ 0)
    (hM : s + 2 + 2 * v ≠ 0) :
    normalizedResidual s r v =
      bellmanPolynomial s r v / bellmanDenominator s v := by
  rw [eq_div_iff]
  · exact normalizedResidual_mul_denominator hs1 hs2 hM
  · unfold bellmanDenominator
    positivity
end FD1D
