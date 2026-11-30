-- Prove2me | solution 1 for LinearMap.IsSymmetric.eigenvalues_eq_courantFischerMaxMin_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:47:10.228093+00:00
-- url     : https://prove2.me/submissions/5348d743-637d-45fa-99eb-215966065e07

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_3c.hex_3d.Thm_LinearMap_rayleighQuotient_toContinuousLinearMap
import Theorems.hex_d8.hex_40.Thm_LinearMap_minRayleighQuotientOn_le_of_mem
import Theorems.hex_5c.hex_a3.Thm_LinearMap_IsSymmetric_eigenvectorBasis_mem_leadingEigenSubspace
import Theorems.hex_44.hex_c7.Thm_LinearMap_IsSymmetric_finrank_leadingEigenSubspace
import Theorems.hex_2d.hex_0b.Thm_LinearMap_IsSymmetric_exists_ne_zero_mem_inf_trailingEigenSubspace_of_finrank_eq_succ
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
    hT.eigenvalues hn i = LinearMap.courantFischerMaxMin T (i.1 + 1) := by
  let L : Submodule 𝕜 E := hT.leadingEigenSubspace hn (Nat.succ_le_of_lt i.2)
  have hLdim : finrank 𝕜 L = i.1 + 1 := by
    simpa [L] using hT.finrank_leadingEigenSubspace hn (Nat.succ_le_of_lt i.2)
  have hLmem : hT.eigenvectorBasis hn i ∈ L := by
    let ii : Fin (i.1 + 1) := ⟨i.1, Nat.lt_succ_self i.1⟩
    have hcast : Fin.castLE (Nat.succ_le_of_lt i.2) ii = i := by
      ext
      simp [ii]
    simpa [L, hcast] using
      hT.eigenvectorBasis_mem_leadingEigenSubspace hn (Nat.succ_le_of_lt i.2) ii
  have hb0 : hT.eigenvectorBasis hn i ≠ 0 := by
    simpa using (hT.eigenvectorBasis hn).toBasis.ne_zero i
  haveI : Nonempty { x : L // (x : E) ≠ 0 } :=
    ⟨⟨⟨hT.eigenvectorBasis hn i, hLmem⟩, hb0⟩⟩
  haveI : Nonempty { U : Submodule 𝕜 E // finrank 𝕜 U = i.1 + 1 } :=
    ⟨⟨L, hLdim⟩⟩
  have hbd :
      BddAbove (Set.range fun U : { U : Submodule 𝕜 E // finrank 𝕜 U = i.1 + 1 } =>
        LinearMap.minRayleighQuotientOn T (U : Submodule 𝕜 E)) := by
    refine ⟨‖T.toContinuousLinearMap‖, ?_⟩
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
      LinearMap.minRayleighQuotientOn T (U : Submodule 𝕜 E) ≤
          LinearMap.rayleighQuotient T (x : E) :=
        LinearMap.minRayleighQuotientOn_le_of_mem T x.property hx0
      _ ≤ ‖T.toContinuousLinearMap‖ := by
        rw [T.rayleighQuotient_toContinuousLinearMap (x : E)]
        exact le_trans (le_abs_self _)
          (T.toContinuousLinearMap.rayleighQuotient_le_norm (x : E))
  apply le_antisymm
  · calc
      hT.eigenvalues hn i ≤ LinearMap.minRayleighQuotientOn T L := by
        unfold LinearMap.minRayleighQuotientOn
        exact le_ciInf fun x =>
          hT.eigenvalues_le_rayleighQuotient_of_mem_leadingEigenSubspace hn i
            x.val.property x.property
      _ ≤ LinearMap.courantFischerMaxMin T (i.1 + 1) := by
        unfold LinearMap.courantFischerMaxMin
        exact le_ciSup hbd ⟨L, hLdim⟩
  · unfold LinearMap.courantFischerMaxMin
    refine ciSup_le fun U => ?_
    obtain ⟨x, hxU, hxTrailing, hx0⟩ :=
      hT.exists_ne_zero_mem_inf_trailingEigenSubspace_of_finrank_eq_succ hn i U U.property
    exact (LinearMap.minRayleighQuotientOn_le_of_mem T hxU hx0).trans
      (hT.rayleighQuotient_le_eigenvalues_of_mem_trailingEigenSubspace hn i hxTrailing hx0)
end LinearMap.IsSymmetric
