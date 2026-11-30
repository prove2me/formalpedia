-- Prove2me | solution 1 for SumsDifferences.CoupledEntropy.isLaw_P
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:06:35.801517+00:00
-- url     : https://prove2.me/submissions/556f6697-e8c4-478b-9c48-6f17fad3c532

module
public import Mathlib
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Theorems.hex_bb.hex_0e.Thm_SumsDifferences_CoupledEntropy_IsLaw_mul
public import Theorems.hex_14.hex_9e.Thm_SumsDifferences_CoupledEntropy_IsLaw_pow


set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledEntropy
theorem _root_.solution {μ ν : AddMonoidAlgebra ℝ G} (hμ : IsLaw μ) (hν : IsLaw ν) (i j : ℕ) :
    IsLaw (P μ ν i j) :=
  (hμ.pow i).mul (hν.pow j)
end SumsDifferences.CoupledEntropy
