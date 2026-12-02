-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.compress_umegaki_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:56:11.051318+00:00
-- url     : https://prove2.me/submissions/bc28190e-0755-4c1b-b683-cd346c695c37

import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Definitions.hex_5a.hex_ee.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportCompression
import Theorems.hex_20.hex_41.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_coe_log_compress_apply
import Theorems.hex_16.hex_60.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_apply_mem_supportSpace
import Theorems.hex_88.hex_0a.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_coe_compress_apply


set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {ρ σ : L H} [Nontrivial (supportSpace σ)]
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hsupp : SupportLE ρ σ) :
    compress σ (ρ * (CFC.log ρ - CFC.log σ)) =
      compress σ ρ * (CFC.log (compress σ ρ) - CFC.log (compress σ σ)) := by
  ext x
  change (supportSpace σ).starProjection
    (ρ (CFC.log ρ (x : H) - CFC.log σ (x : H))) =
    (compress σ ρ ((CFC.log (compress σ ρ) - CFC.log (compress σ σ)) x) : H)
  rw [coe_compress_apply hρ hsupp]
  change _ = ρ ((CFC.log (compress σ ρ) x : H) - (CFC.log (compress σ σ) x : H))
  rw [coe_log_compress_apply hρ hsupp, coe_log_compress_apply hσ (le_refl _)]
  exact (supportSpace σ).starProjection_eq_self_iff.mpr (apply_mem_supportSpace hρ hsupp _)
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
