-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.coe_aeval_compress_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:53:02.45967+00:00
-- url     : https://prove2.me/submissions/e2487dc7-c766-4fae-883d-c0a43d297bc0

import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Definitions.hex_5a.hex_ee.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportCompression
import Theorems.hex_3b.hex_2f.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_aeval_apply_eigenvector_lm
import Theorems.hex_88.hex_0a.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_coe_compress_apply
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
    (hA : 0 ≤ A) (hsupp : SupportLE A σ) (q : Polynomial ℝ) (x : supportSpace σ) :
    (Polynomial.aeval (compress σ A) q x : H) = Polynomial.aeval A q (x : H) := by
  classical
  have hp := (LinearMap.nonneg_iff_isPositive (compress σ A)).mp (compress_nonneg hA)
  let b := hp.isSymmetric.eigenvectorBasis rfl
  let eig := hp.isSymmetric.eigenvalues rfl
  have heig (i) : compress σ A (b i) = (eig i : ℂ) • b i :=
    hp.isSymmetric.apply_eigenvectorBasis rfl i
  have heigH (i) : A (b i : H) = (eig i : ℂ) • (b i : H) := by
    rw [← coe_compress_apply hA hsupp (b i)]
    exact congrArg (fun y : supportSpace σ => (y : H)) (heig i)
  have heq : (supportSpace σ).subtype ∘ₗ Polynomial.aeval (compress σ A) q =
      Polynomial.aeval A q ∘ₗ (supportSpace σ).subtype := by
    apply b.toBasis.ext
    intro i
    change (Polynomial.aeval (compress σ A) q (b i) : H) =
      Polynomial.aeval A q (b i : H)
    rw [aeval_apply_eigenvector_lm _ _ _ (heig i),
      aeval_apply_eigenvector_lm _ _ _ (heigH i)]
    rfl
  exact congrArg (fun T : supportSpace σ →ₗ[ℂ] H => T x) heq
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
