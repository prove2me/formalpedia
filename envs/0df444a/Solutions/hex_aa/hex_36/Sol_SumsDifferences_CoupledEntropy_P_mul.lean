-- Prove2me | solution 1 for SumsDifferences.CoupledEntropy.P_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:50:18.647574+00:00
-- url     : https://prove2.me/submissions/79e11ffb-710f-4af7-96b4-79a759d6ab95

module
public import Mathlib
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore

set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
omit [DecidableEq G]
namespace SumsDifferences.CoupledEntropy
theorem _root_.solution (μ ν : AddMonoidAlgebra ℝ G) (i j k l : ℕ) :
    P μ ν i j * P μ ν k l = P μ ν (i + k) (j + l) := by
  simp only [P, pow_add]; ring
end SumsDifferences.CoupledEntropy
