-- Prove2me | solution 1 for QuantumChannel.continuousLinearMap_eq_sum_outer_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:56:00.748941+00:00
-- url     : https://prove2.me/submissions/2d2d89d3-8b7d-4466-8d4a-cd022f403e9c

import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_0f.hex_95.Def_Quantum_QuantumMechanics_OperatorInstances
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic

set_option autoImplicit true
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
open QuantumChannel
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
namespace QuantumChannel
theorem _root_.solution
    {ℋ : Type u} [Qudit ℋ] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ ℋ) (T : B ℋ) :
    T = ∑ i : ι, (outer_product (b i) (T (b i))).toContinuousLinearMap := by
  ext x
  have hsum : T x = ∑ i : ι, inner ℂ (b i) x • T (b i) := by
    simpa using congrArg T (b.sum_repr' x).symm
  calc
    T x = ∑ i : ι, inner ℂ (b i) x • T (b i) := hsum
    _ = (∑ i : ι, (outer_product (b i) (T (b i))).toContinuousLinearMap) x := by
      simp [ContinuousLinearMap.sum_apply, outer_product_eq_rankOne]
end QuantumChannel
