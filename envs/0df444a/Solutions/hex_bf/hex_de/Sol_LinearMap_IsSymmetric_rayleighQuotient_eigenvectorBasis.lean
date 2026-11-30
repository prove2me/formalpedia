-- Prove2me | solution 1 for LinearMap.IsSymmetric.rayleighQuotient_eigenvectorBasis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:13:13.981221+00:00
-- url     : https://prove2.me/submissions/c1d52a34-a7e0-42fc-a559-2e8b08ae3bb5

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin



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
theorem _root_.solution {n : ℕ} (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) (i : Fin n) :
    LinearMap.rayleighQuotient T (hT.eigenvectorBasis hn i) =
      hT.eigenvalues hn i := by
  unfold LinearMap.rayleighQuotient
  rw [hT.apply_eigenvectorBasis hn i]
  simp [inner_smul_left, OrthonormalBasis.norm_eq_one]
end LinearMap.IsSymmetric
