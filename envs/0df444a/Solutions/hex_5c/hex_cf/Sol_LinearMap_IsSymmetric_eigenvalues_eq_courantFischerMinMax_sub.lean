-- Prove2me | solution 1 for LinearMap.IsSymmetric.eigenvalues_eq_courantFischerMinMax_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:26:39.467428+00:00
-- url     : https://prove2.me/submissions/dfe23526-ffe8-428a-84e8-f0797b420c44

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_3c.hex_3d.Thm_LinearMap_rayleighQuotient_toContinuousLinearMap
import Theorems.hex_b6.hex_d8.Thm_LinearMap_le_maxRayleighQuotientOn_of_mem
import Theorems.hex_ef.hex_5c.Thm_LinearMap_IsSymmetric_eigenvectorBasis_mem_trailingEigenSubspace
import Theorems.hex_f2.hex_f4.Thm_LinearMap_IsSymmetric_finrank_trailingEigenSubspace
import Theorems.hex_6c.hex_11.Thm_LinearMap_IsSymmetric_exists_ne_zero_mem_inf_leadingEigenSubspace_of_finrank_eq_sub
import Theorems.hex_64.hex_22.Thm_LinearMap_IsSymmetric_eigenvalues_le_rayleighQuotient_of_mem_leadingEigenSubspace
import Theorems.hex_97.hex_59.Thm_LinearMap_IsSymmetric_rayleighQuotient_le_eigenvalues_of_mem_trailingEigenSubspace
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
theorem _root_.solution {n : ℕ}
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) (i : Fin n) :
    hT.eigenvalues hn i = LinearMap.courantFischerMinMax T (n - i.1) := by
  let R : Submodule 𝕜 E := hT.trailingEigenSubspace hn i
  have hRdim : finrank 𝕜 R = n - i.1 := by
    simpa [R] using hT.finrank_trailingEigenSubspace hn i
  have hpos : 0 < n - i.1 := Nat.sub_pos_of_lt i.2
  have hRmem : hT.eigenvectorBasis hn i ∈ R := by
    let j0 : Fin (n - i.1) := ⟨0, hpos⟩
    have hcast :
        (Fin.natAdd_castLEEmb (Nat.sub_le n i.1) j0 : Fin n) = i := by
      ext
      simp [Fin.natAdd_castLEEmb, j0]
      omega
    simpa [R, hcast] using hT.eigenvectorBasis_mem_trailingEigenSubspace hn i j0
  have hb0 : hT.eigenvectorBasis hn i ≠ 0 := by
    simpa using (hT.eigenvectorBasis hn).toBasis.ne_zero i
  haveI : Nonempty { x : R // (x : E) ≠ 0 } :=
    ⟨⟨⟨hT.eigenvectorBasis hn i, hRmem⟩, hb0⟩⟩
  haveI : Nonempty { U : Submodule 𝕜 E // finrank 𝕜 U = n - i.1 } :=
    ⟨⟨R, hRdim⟩⟩
  have hbd :
      BddBelow (Set.range fun U : { U : Submodule 𝕜 E // finrank 𝕜 U = n - i.1 } =>
        LinearMap.maxRayleighQuotientOn T (U : Submodule 𝕜 E)) := by
    refine ⟨-‖T.toContinuousLinearMap‖, ?_⟩
    rintro _ ⟨U, rfl⟩
    have hUpos : 0 < finrank 𝕜 (U : Submodule 𝕜 E) := by
      rw [U.property]
      omega
    haveI : Nontrivial (U : Submodule 𝕜 E) := Module.nontrivial_of_finrank_pos hUpos
    obtain ⟨x, hx0U⟩ := exists_ne (0 : (U : Submodule 𝕜 E))
    have hx0 : (x : E) ≠ 0 := by
      intro hx
      exact hx0U (Subtype.ext hx)
    calc
      -‖T.toContinuousLinearMap‖ ≤ LinearMap.rayleighQuotient T (x : E) := by
        rw [T.rayleighQuotient_toContinuousLinearMap (x : E)]
        have h := T.toContinuousLinearMap.rayleighQuotient_le_norm (x : E)
        exact neg_le.mp (le_trans (neg_le_abs _) h)
      _ ≤ LinearMap.maxRayleighQuotientOn T (U : Submodule 𝕜 E) :=
        LinearMap.le_maxRayleighQuotientOn_of_mem T x.property hx0
  apply le_antisymm
  · unfold LinearMap.courantFischerMinMax
    refine le_ciInf fun U => ?_
    obtain ⟨x, hxU, hxLeading, hx0⟩ :=
      hT.exists_ne_zero_mem_inf_leadingEigenSubspace_of_finrank_eq_sub hn i U U.property
    exact (hT.eigenvalues_le_rayleighQuotient_of_mem_leadingEigenSubspace hn i hxLeading hx0).trans
      (LinearMap.le_maxRayleighQuotientOn_of_mem T hxU hx0)
  · unfold LinearMap.courantFischerMinMax
    calc
      (⨅ U : { U : Submodule 𝕜 E // finrank 𝕜 U = n - i.1 },
          LinearMap.maxRayleighQuotientOn T (U : Submodule 𝕜 E)) ≤
          LinearMap.maxRayleighQuotientOn T R := by
        exact ciInf_le hbd ⟨R, hRdim⟩
      _ ≤ hT.eigenvalues hn i := by
        unfold LinearMap.maxRayleighQuotientOn
        exact ciSup_le fun x =>
          hT.rayleighQuotient_le_eigenvalues_of_mem_trailingEigenSubspace hn i
            x.val.property x.property
end LinearMap.IsSymmetric
