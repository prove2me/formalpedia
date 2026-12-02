-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.maxRelEntropyNN_eq_log_sInf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:43:49.885402+00:00
-- url     : https://prove2.me/submissions/369bfc25-c133-4eaf-9497-7749492bcaa0

import Definitions.hex_c8.hex_a6.Def_Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Defs
import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_6f.hex_8a.Def_Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Monotonicity
import Theorems.hex_92.hex_98.Thm_SandwichedRenyiRelativeEntropy_sInf_maxRelSet_eq_norm
import Theorems.hex_b3.hex_ef.Thm_SandwichedRenyiRelativeEntropy_maxRelEntropyNN_eq_log_norm

set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution {ρ σ : L ℋ}
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hsupp : SupportLE ρ σ) :
    maxRelEntropyNN ρ σ = ((Real.log (sInf (maxRelSet ρ σ)) : ℝ) : EReal) := by
  rw [maxRelEntropyNN_eq_log_norm hsupp, sInf_maxRelSet_eq_norm hρ hσ hsupp]
end SandwichedRenyiRelativeEntropy
