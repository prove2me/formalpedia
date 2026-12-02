-- Prove2me | solution 1 for QuantumChannel.trace_outer_product_basisFun
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:47:15.447421+00:00
-- url     : https://prove2.me/submissions/cbc89d02-3321-4680-8252-ed758a3c72fd

import Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations
import Mathlib.Analysis.InnerProductSpace.Trace
import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus

set_option autoImplicit true
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
namespace QuantumChannel
theorem _root_.solution
    {κ : Type u} [DecidableEq κ] [Fintype κ]
    (a b : κ) :
    Tr (outer_product (EuclideanSpace.basisFun κ ℂ a) (EuclideanSpace.basisFun κ ℂ b)) =
      if a = b then 1 else 0 := by
  rw [outer_product_eq_rankOne, InnerProductSpace.trace_rankOne]
  by_cases hab : a = b
  · subst hab
    simp [EuclideanSpace.basisFun_apply]
  · simpa [hab] using (EuclideanSpace.basisFun κ ℂ).inner_eq_ite a b
end QuantumChannel
