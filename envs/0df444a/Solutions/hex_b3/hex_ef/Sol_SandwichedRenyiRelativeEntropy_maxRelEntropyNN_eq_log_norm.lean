-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.maxRelEntropyNN_eq_log_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:42:23.098777+00:00
-- url     : https://prove2.me/submissions/bfe1a463-2776-4c6f-b124-f64a91cfba1b

import Definitions.hex_c8.hex_a6.Def_Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Defs
import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_6f.hex_8a.Def_Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Monotonicity

set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution {ρ σ : L ℋ}
    (hsupp : SupportLE ρ σ) :
    maxRelEntropyNN ρ σ =
      ((Real.log ‖CFC.rpow σ (-(1/2)) * ρ * CFC.rpow σ (-(1/2))‖ : ℝ) : EReal) := by
  unfold maxRelEntropyNN; rw [if_pos hsupp]
end SandwichedRenyiRelativeEntropy
