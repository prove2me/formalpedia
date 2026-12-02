-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.spectrum_compress_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:53:04.722977+00:00
-- url     : https://prove2.me/submissions/c013d9e5-96dd-4d55-8f7f-9cd733b2d134

import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Definitions.hex_5a.hex_ee.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportCompression
import Theorems.hex_d4.hex_b3.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_mem_spectrum_real_lm_iff
import Theorems.hex_88.hex_0a.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_coe_compress_apply


set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {A σ : L H} [Nontrivial (supportSpace σ)]
    (hA : 0 ≤ A) (hsupp : SupportLE A σ) :
    spectrum ℝ (compress σ A) ⊆ spectrum ℝ A := by
  intro r hr
  have hev := Module.End.HasEigenvalue.of_mem_spectrum (mem_spectrum_real_lm_iff.mp hr)
  obtain ⟨v, hv, hv0⟩ := hev.exists_hasEigenvector
  have hv' : compress σ A v = (r : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv
  have he : A (v : H) = (r : ℂ) • (v : H) := by
    rw [← coe_compress_apply hA hsupp v]
    exact congrArg (fun y : supportSpace σ => (y : H)) hv'
  apply mem_spectrum_real_lm_iff.mpr
  apply Module.End.HasEigenvalue.mem_spectrum
  apply Module.End.hasEigenvalue_of_hasEigenvector
  exact ⟨Module.End.mem_eigenspace_iff.mpr he, fun hz => hv0 (Subtype.ext hz)⟩
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
