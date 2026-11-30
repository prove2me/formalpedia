-- Prove2me | solution 1 for LinearMap.IsSymmetric.finrank_leadingEigenSubspace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:11:20.723159+00:00
-- url     : https://prove2.me/submissions/49f0c578-ae38-4c65-941d-2e13d7f268fd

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
theorem _root_.solution {n k : ℕ} (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) (hk : k ≤ n) :
    finrank 𝕜 (hT.leadingEigenSubspace hn hk) = k := by
  unfold leadingEigenSubspace
  rw [finrank_span_eq_card]
  · simp
  · exact (hT.eigenvectorBasis hn).toBasis.linearIndependent.comp
      (fun i : Fin k => Fin.castLE hk i) (Fin.castLE_injective hk)
end LinearMap.IsSymmetric
