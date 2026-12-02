-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.trace_lift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:48:24.556365+00:00
-- url     : https://prove2.me/submissions/c1c635a8-ec35-41df-8710-109d86effecc

import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport

set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit
omit [Nontrivial H]
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution (σ : L H) (A : L (supportSpace σ)) : Tr (lift σ A) = Tr A := by
  unfold lift
  rw [LinearMap.trace_comp_comm' (A ∘ₗ (supportSpace σ).orthogonalProjection.toLinearMap)
    (supportSpace σ).subtype]
  congr 1
  ext x
  change (A ((supportSpace σ).orthogonalProjection (x : H)) : H) = (A x : H)
  rw [Submodule.orthogonalProjection_mem_subspace_eq_self]
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
