-- Prove2me | solution 1 for Nikodym.LowerBound.natDegree_lineRes_monomial_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:40:31.714737+00:00
-- url     : https://prove2.me/submissions/6aa1586d-c0f3-4b66-b423-22aaddff8d2a

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)
namespace Nikodym.LowerBound
theorem _root_.solution (α : Fin d →₀ ℕ) (a : K) :
    (lineRes b v (monomial α a)).natDegree ≤ α.degree := by
  rw [lineRes, aeval_monomial, Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Finsupp.prod, Finsupp.degree_apply]
  refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine Polynomial.natDegree_pow_le.trans ?_
  calc α i * (Polynomial.C (b i) + Polynomial.C (v i) * Polynomial.X).natDegree
      ≤ α i * 1 := by
        refine Nat.mul_le_mul_left _ ?_
        rw [add_comm]
        exact Polynomial.natDegree_linear_le
    _ = α i := mul_one _
end Nikodym.LowerBound
