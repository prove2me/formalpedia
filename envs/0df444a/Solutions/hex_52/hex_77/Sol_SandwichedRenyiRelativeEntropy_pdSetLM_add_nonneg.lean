-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.pdSetLM_add_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:43:23.587933+00:00
-- url     : https://prove2.me/submissions/688a32ce-9b5e-43b7-9f2e-896247ce023d

import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
import Definitions.hex_38.hex_5a.Def_Quantum_QuantumEntropy_Common_PositiveDefinitePerturbation
import Theorems.hex_3f.hex_30.Thm_GeneralizedPerspectiveFunction_pdSet_membership_certificate


set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {A B : L ℋ} (hA : 0 ≤ A) (hB : B ∈ pdSetLM (ℋ := ℋ)) :
    (A + B) ∈ pdSetLM (ℋ := ℋ) := by
  change (A + B).toContinuousLinearMap ∈ pdSet (ℋ := ℋ)
  apply (pdSet_membership_certificate _).2
  exact IsStrictlyPositive.nonneg_add
    ((ContinuousLinearMap.coe_le_coe_iff
      (0 : ℋ →L[ℂ] ℋ) A.toContinuousLinearMap).1 hA)
    ((pdSet_membership_certificate B.toContinuousLinearMap).1 hB)
end SandwichedRenyiRelativeEntropy
