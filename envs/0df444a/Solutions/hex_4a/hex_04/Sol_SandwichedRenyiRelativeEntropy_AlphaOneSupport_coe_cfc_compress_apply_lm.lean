-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.coe_cfc_compress_apply_lm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:54:36.903915+00:00
-- url     : https://prove2.me/submissions/cfdf643d-eba6-4742-b8d2-75e50977c503

import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Definitions.hex_5a.hex_ee.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportCompression
import Theorems.hex_d6.hex_9d.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_exists_cfc_polynomial_lm
import Theorems.hex_84.hex_c6.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_spectrum_compress_subset
import Theorems.hex_95.hex_b0.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_coe_aeval_compress_apply
import Theorems.hex_20.hex_14.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_compress_nonneg


set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {A σ : L H} [Nontrivial (supportSpace σ)]
    (hA : 0 ≤ A) (hsupp : SupportLE A σ) (f : ℝ → ℝ) (x : supportSpace σ) :
    (cfc f (compress σ A) x : H) = cfc f A (x : H) := by
  obtain ⟨q, hq, hAq⟩ := exists_cfc_polynomial_lm (IsSelfAdjoint.of_nonneg hA) f
  have hcq : cfc f (compress σ A) = Polynomial.aeval (compress σ A) q := by
    calc
      cfc f (compress σ A) = cfc q.eval (compress σ A) :=
        cfc_congr (fun r hr => (hq r (spectrum_compress_subset hA hsupp hr)).symm)
      _ = Polynomial.aeval (compress σ A) q :=
        cfc_polynomial q _ (IsSelfAdjoint.of_nonneg (compress_nonneg hA))
  rw [hcq, hAq]
  exact coe_aeval_compress_apply hA hsupp q x
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
