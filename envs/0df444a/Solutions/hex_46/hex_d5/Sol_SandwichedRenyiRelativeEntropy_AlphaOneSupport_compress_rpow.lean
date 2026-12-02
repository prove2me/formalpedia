-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.compress_rpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:56:10.536718+00:00
-- url     : https://prove2.me/submissions/447c7f2f-d02c-4d56-b61b-782a62337184

import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Definitions.hex_5a.hex_ee.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportCompression
import Theorems.hex_79.hex_99.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_coe_rpow_compress_apply

set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {A σ : L H} [Nontrivial (supportSpace σ)]
    (hA : 0 ≤ A) (hsupp : SupportLE A σ) (t : ℝ) :
    compress σ (CFC.rpow A t) = CFC.rpow (compress σ A) t := by
  ext x
  change (supportSpace σ).starProjection (CFC.rpow A t (x : H)) =
    (CFC.rpow (compress σ A) t x : H)
  rw [← coe_rpow_compress_apply hA hsupp]
  exact (supportSpace σ).starProjection_eq_self_iff.mpr (Subtype.property _)
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
