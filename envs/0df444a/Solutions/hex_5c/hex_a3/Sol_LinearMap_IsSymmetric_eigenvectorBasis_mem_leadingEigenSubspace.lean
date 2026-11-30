-- Prove2me | solution 1 for LinearMap.IsSymmetric.eigenvectorBasis_mem_leadingEigenSubspace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:11:50.057419+00:00
-- url     : https://prove2.me/submissions/c1ea59f2-d22e-4550-8e51-52a8f1244a3f

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer

set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
open LinearMap.IsSymmetric
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E}
local notation "⟪" x ", " y "⟫" => inner 𝕜 x y
namespace LinearMap.IsSymmetric
theorem _root_.solution {n k : ℕ} (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) (hk : k ≤ n) (i : Fin k) :
    hT.eigenvectorBasis hn (Fin.castLE hk i) ∈ hT.leadingEigenSubspace hn hk :=
  Submodule.subset_span ⟨i, rfl⟩
end LinearMap.IsSymmetric
