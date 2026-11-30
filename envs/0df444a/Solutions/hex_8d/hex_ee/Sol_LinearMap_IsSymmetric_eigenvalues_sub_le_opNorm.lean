-- Prove2me | solution 1 for LinearMap.IsSymmetric.eigenvalues_sub_le_opNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:53:01.070644+00:00
-- url     : https://prove2.me/submissions/00e50893-7ee0-4eaa-be2b-6978e6a1a4a1

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
import Theorems.hex_d4.hex_0b.Thm_LinearMap_abs_rayleighQuotient_sub_le_opNorm
import Theorems.hex_78.hex_3f.Thm_LinearMap_IsSymmetric_eigenvalues_eq_courantFischerMaxMin_succ
import Theorems.hex_64.hex_22.Thm_LinearMap_IsSymmetric_eigenvalues_le_rayleighQuotient_of_mem_leadingEigenSubspace
import Theorems.hex_44.hex_c7.Thm_LinearMap_IsSymmetric_finrank_leadingEigenSubspace
import Theorems.hex_d8.hex_40.Thm_LinearMap_minRayleighQuotientOn_le_of_mem
import Theorems.hex_3c.hex_3d.Thm_LinearMap_rayleighQuotient_toContinuousLinearMap
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin



set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable [FiniteDimensional 𝕜 E]
variable [FiniteDimensional 𝕜 F]
open LinearMap.IsSymmetric
variable {A B : E →ₗ[𝕜] E}
namespace LinearMap.IsSymmetric
theorem _root_.solution {n : ℕ} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hn : finrank 𝕜 E = n) (i : Fin n) :
    hA.eigenvalues hn i - hB.eigenvalues hn i ≤
      ‖(A - B).toContinuousLinearMap‖ := by
  let L : Submodule 𝕜 E := hA.leadingEigenSubspace hn (Nat.succ_le_of_lt i.2)
  have hLdim : finrank 𝕜 L = i.1 + 1 := by
    simpa [L] using hA.finrank_leadingEigenSubspace hn (Nat.succ_le_of_lt i.2)
  have hbd :
      BddAbove (Set.range fun U : { U : Submodule 𝕜 E // finrank 𝕜 U = i.1 + 1 } =>
        minRayleighQuotientOn B (U : Submodule 𝕜 E)) := by
    refine ⟨‖B.toContinuousLinearMap‖, ?_⟩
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
      minRayleighQuotientOn B (U : Submodule 𝕜 E) ≤ rayleighQuotient B (x : E) :=
        minRayleighQuotientOn_le_of_mem B x.property hx0
      _ ≤ ‖B.toContinuousLinearMap‖ := by
        rw [B.rayleighQuotient_toContinuousLinearMap (x : E)]
        exact le_trans (le_abs_self _)
          (B.toContinuousLinearMap.rayleighQuotient_le_norm (x : E))
  have hL_le_cf :
      minRayleighQuotientOn B L ≤ courantFischerMaxMin B (i.1 + 1) := by
    unfold courantFischerMaxMin
    exact le_ciSup hbd ⟨L, hLdim⟩
  have hA_le_min :
      hA.eigenvalues hn i - ‖(A - B).toContinuousLinearMap‖ ≤
        minRayleighQuotientOn B L := by
    have hLpos : 0 < finrank 𝕜 L := by
      rw [hLdim]
      omega
    haveI : Nontrivial L := Module.nontrivial_of_finrank_pos hLpos
    obtain ⟨x0, hx0L⟩ := exists_ne (0 : L)
    have hx0 : (x0 : E) ≠ 0 := by
      intro h
      exact hx0L (Subtype.ext h)
    haveI : Nonempty { x : L // (x : E) ≠ 0 } := ⟨⟨x0, hx0⟩⟩
    unfold minRayleighQuotientOn
    refine le_ciInf fun x => ?_
    have hxLeading :
        (x : E) ∈ hA.leadingEigenSubspace hn (Nat.succ_le_of_lt i.2) := x.val.property
    have hA_le_ray :
        hA.eigenvalues hn i ≤ rayleighQuotient A (x : E) :=
      hA.eigenvalues_le_rayleighQuotient_of_mem_leadingEigenSubspace hn i hxLeading x.property
    have hpert := abs_rayleighQuotient_sub_le_opNorm A B (x : E)
    have hray :
        rayleighQuotient A (x : E) ≤
          rayleighQuotient B (x : E) + ‖(A - B).toContinuousLinearMap‖ := by
      nlinarith [le_of_abs_le hpert]
    nlinarith
  have hcf := hB.eigenvalues_eq_courantFischerMaxMin_succ hn i
  nlinarith
end LinearMap.IsSymmetric
