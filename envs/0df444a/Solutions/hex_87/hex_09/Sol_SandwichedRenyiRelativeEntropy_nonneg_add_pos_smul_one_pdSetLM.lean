-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.nonneg_add_pos_smul_one_pdSetLM
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:59:18.208814+00:00
-- url     : https://prove2.me/submissions/53baf445-3cfc-49fd-8252-c4b15bf0a06b

import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
import Definitions.hex_38.hex_5a.Def_Quantum_QuantumEntropy_Common_PositiveDefinitePerturbation
import Theorems.hex_52.hex_77.Thm_SandwichedRenyiRelativeEntropy_pdSetLM_add_nonneg
import Theorems.hex_a2.hex_4c.Thm_SandwichedRenyiRelativeEntropy_pos_smul_one_pdSetLM

set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {A : L ℋ} (hA : 0 ≤ A) {ε : ℝ} (hε : 0 < ε) :
    (A + (ε : ℂ) • (1 : L ℋ)) ∈ pdSetLM (ℋ := ℋ) :=
  pdSetLM_add_nonneg hA (pos_smul_one_pdSetLM hε)
end SandwichedRenyiRelativeEntropy
