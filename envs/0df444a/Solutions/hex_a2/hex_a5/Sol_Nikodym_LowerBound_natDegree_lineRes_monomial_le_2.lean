-- Prove2me | solution 2 for Nikodym.LowerBound.natDegree_lineRes_monomial_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:06:19.852747+00:00
-- url     : https://prove2.me/submissions/13d5cf75-6d65-4a47-8b45-e187223f1fa3

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)

theorem solution (α : Fin d →₀ ℕ) (a : K) :
    (lineRes b v (monomial α a)).natDegree ≤ α.degree := by
  rw [lineRes, MvPolynomial.aeval_monomial]
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 : (algebraMap K (Polynomial K) a).natDegree = 0 := by
    rw [Polynomial.algebraMap_eq]; exact Polynomial.natDegree_C a
  have hlin : ∀ i, (Polynomial.C (b i) + Polynomial.C (v i) * Polynomial.X).natDegree ≤ 1 := by
    intro i
    rw [add_comm]
    exact Polynomial.natDegree_linear_le
  have h2 : (α.prod fun i k => (Polynomial.C (b i) + Polynomial.C (v i) * Polynomial.X) ^ k).natDegree
      ≤ α.degree := by
    unfold Finsupp.prod
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    unfold Finsupp.degree
    apply Finset.sum_le_sum
    intro i _
    refine (Polynomial.natDegree_pow_le).trans ?_
    have := hlin i
    nlinarith
  omega

