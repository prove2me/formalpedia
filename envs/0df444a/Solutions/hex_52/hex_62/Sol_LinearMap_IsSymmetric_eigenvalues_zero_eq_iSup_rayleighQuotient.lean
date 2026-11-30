-- Prove2me | solution 1 for LinearMap.IsSymmetric.eigenvalues_zero_eq_iSup_rayleighQuotient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:46:30.593608+00:00
-- url     : https://prove2.me/submissions/63f45c25-0021-4faa-8401-4043b92d9fbc

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_5e.hex_1f.Thm_LinearMap_bddAbove_range_rayleighQuotient
import Theorems.hex_f6.hex_82.Thm_LinearMap_IsSymmetric_hasEigenvalue_iSup_rayleigh
import Theorems.hex_bf.hex_de.Thm_LinearMap_IsSymmetric_rayleighQuotient_eigenvectorBasis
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
theorem _root_.solution {n : ℕ} [Nontrivial E]
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n + 1) :
    hT.eigenvalues hn 0 =
      ⨆ x : { x : E // x ≠ 0 }, LinearMap.rayleighQuotient T x := by
  apply le_antisymm
  · calc
      hT.eigenvalues hn 0 =
          LinearMap.rayleighQuotient T (hT.eigenvectorBasis hn 0) := by
        rw [hT.rayleighQuotient_eigenvectorBasis hn 0]
      _ ≤ ⨆ x : { x : E // x ≠ 0 }, LinearMap.rayleighQuotient T x := by
        have hx : hT.eigenvectorBasis hn 0 ≠ 0 := by
          simpa using (hT.eigenvectorBasis hn).toBasis.ne_zero 0
        exact le_ciSup (bddAbove_range_rayleighQuotient T)
          ⟨hT.eigenvectorBasis hn 0, hx⟩
  · have hsup :
        Module.End.HasEigenvalue T
          (⨆ x : { x : E // x ≠ 0 }, LinearMap.rayleighQuotient T x : ℝ) := by
      simpa [LinearMap.rayleighQuotient] using hT.hasEigenvalue_iSup_rayleigh
    obtain ⟨i, hi⟩ := hT.exists_eigenvalues_eq hn hsup
    rw [← RCLike.ofReal_injective hi]
    exact hT.eigenvalues_antitone hn (Fin.zero_le i)
end LinearMap.IsSymmetric
