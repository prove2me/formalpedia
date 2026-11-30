-- Prove2me | solution 1 for FactorialHypergraph.sum_vonMangoldt_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:56:05.66318+00:00
-- url     : https://prove2.me/submissions/3cfe4595-cb9e-42bf-ab42-7f407dd96c90

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n ≤ (Real.log 4 + 4) * N := by
  have h := Chebyshev.psi_le_const_mul_self (x := (N : ℝ)) (by positivity)
  rw [Chebyshev.psi] at h
  simpa [Nat.floor_natCast, show Finset.Ioc 0 N = Finset.Icc 1 N from rfl] using h
end FactorialHypergraph
