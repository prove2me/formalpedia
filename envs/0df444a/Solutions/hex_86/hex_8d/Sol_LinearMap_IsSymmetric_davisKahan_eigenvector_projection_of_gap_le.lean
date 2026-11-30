-- Prove2me | solution 1 for LinearMap.IsSymmetric.davisKahan_eigenvector_projection_of_gap_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:54:47.076768+00:00
-- url     : https://prove2.me/submissions/5217195b-3a3d-414c-a048-4dd334091e45

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
import Theorems.hex_a3.hex_6a.Thm_LinearMap_IsSymmetric_eigenvectorBasis_mem_spectralSubspace
import Theorems.hex_1e.hex_19.Thm_LinearMap_IsSymmetric_spectralSubspace_eq_orthogonal_span_eigenvectorBasis
import Theorems.hex_99.hex_18.Thm_LinearMap_IsSymmetric_spectralProjection_eq_self_iff
import Theorems.hex_a3.hex_3a.Thm_LinearMap_IsSymmetric_davisKahan_spectralProjection_centered
import Theorems.hex_42.hex_90.Thm_LinearMap_IsSymmetric_abs_eigenvalues_sub_le_opNorm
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
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {A0 B0 : V →ₗ[ℝ] V}
namespace LinearMap.IsSymmetric
theorem _root_.solution {n : ℕ}
    (hA : A0.IsSymmetric) (hB : B0.IsSymmetric) (hn : finrank ℝ V = n)
    (k : Fin n) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ i : Fin n, i ≠ k →
      δ ≤ |hA.eigenvalues hn k - hA.eigenvalues hn i|) :
    ‖(((ℝ ∙ hB.eigenvectorBasis hn k)ᗮ).starProjection
        (hA.eigenvectorBasis hn k) : V)‖ ≤
      2 * ‖(A0 - B0).toContinuousLinearMap‖ / δ := by
  let eps : ℝ := ‖(A0 - B0).toContinuousLinearMap‖
  let u : V := hA.eigenvectorBasis hn k
  let v : V := hB.eigenvectorBasis hn k
  let K : Submodule ℝ V := ℝ ∙ v
  by_cases hlarge : δ ≤ 2 * eps
  · have hu_norm : ‖u‖ = 1 := by
      simp [u]
    have hproj_le_one : ‖Kᗮ.starProjection u‖ ≤ 1 := by
      exact (Submodule.norm_starProjection_apply_le (K := Kᗮ) u).trans_eq hu_norm
    have hone_le : 1 ≤ 2 * eps / δ := by
      exact (le_div_iff₀ hδ).mpr (by simpa using hlarge)
    simpa [eps, u, v, K] using hproj_le_one.trans hone_le
  · have hsmall : 2 * eps < δ := lt_of_not_ge hlarge
    have heps_lt_half : eps < δ / 2 := by nlinarith
    let lam : ℝ := hA.eigenvalues hn k
    let I : Set ℝ := {lam}
    let J : Set ℝ := {mu : ℝ | mu ≠ hB.eigenvalues hn k}
    have hB_distinct : ∀ j : Fin n, j ≠ k →
        hB.eigenvalues hn j ≠ hB.eigenvalues hn k := by
      intro j hjne hmu
      have hgap_j : δ ≤ |hA.eigenvalues hn k - hA.eigenvalues hn j| :=
        hgap j hjne
      have hwj : |hA.eigenvalues hn j - hB.eigenvalues hn j| ≤ eps := by
        simpa [eps] using hA.abs_eigenvalues_sub_le_opNorm hB hn j
      have hwk : |hA.eigenvalues hn k - hB.eigenvalues hn k| ≤ eps := by
        simpa [eps] using hA.abs_eigenvalues_sub_le_opNorm hB hn k
      have htri :
          |hA.eigenvalues hn k - hA.eigenvalues hn j| ≤
            |hA.eigenvalues hn k - hB.eigenvalues hn k| +
              |hA.eigenvalues hn j - hB.eigenvalues hn j| := by
        simpa [hmu, abs_sub_comm] using
          abs_sub_le (hA.eigenvalues hn k) (hB.eigenvalues hn k)
            (hA.eigenvalues hn j)
      nlinarith
    have hJdist : ∀ j : Fin n, hB.eigenvalues hn j ∈ J →
        δ / 2 ≤ |hB.eigenvalues hn j - lam| := by
      intro j hj
      have hjne : j ≠ k := by
        intro h
        exact hj (by simp [h])
      have hgap_j : δ ≤ |hA.eigenvalues hn k - hA.eigenvalues hn j| :=
        hgap j hjne
      have hwj : |hA.eigenvalues hn j - hB.eigenvalues hn j| ≤ eps := by
        simpa [eps] using hA.abs_eigenvalues_sub_le_opNorm hB hn j
      have htri :
          |hA.eigenvalues hn k - hA.eigenvalues hn j| ≤
            |hA.eigenvalues hn j - hB.eigenvalues hn j| +
              |hB.eigenvalues hn j - hA.eigenvalues hn k| := by
        have h := abs_sub_le (hA.eigenvalues hn k) (hB.eigenvalues hn j)
          (hA.eigenvalues hn j)
        simpa [abs_sub_comm, add_comm, add_left_comm, add_assoc] using h
      dsimp [lam]
      nlinarith
    have hIzero : ∀ i : Fin n, hA.eigenvalues hn i ∈ I →
        |hA.eigenvalues hn i - lam| ≤ 0 := by
      intro i hi
      rw [Set.mem_singleton_iff] at hi
      rw [hi, sub_self, abs_zero]
    have hproj_bound :
        ‖(hB.spectralProjection hn J).toContinuousLinearMap.comp
            (hA.spectralProjection hn I).toContinuousLinearMap‖ ≤ eps / (δ / 2) := by
      simpa [eps] using
        (davisKahan_spectralProjection_centered (A := A0) (B := B0)
          (hA := hA) (hB := hB) (hn := hn) (I := I) (J := J)
          (c := lam) (r := 0) (δ := δ / 2) (by norm_num) (half_pos hδ)
          hIzero (by simpa [zero_add] using hJdist))
    have hu_mem : u ∈ hA.spectralSubspace hn I := by
      exact hA.eigenvectorBasis_mem_spectralSubspace hn (by simp [I, lam])
    have hPu : hA.spectralProjection hn I u = u :=
      (hA.spectralProjection_eq_self_iff hn I).mpr hu_mem
    have hsubB : hB.spectralSubspace hn J = Kᗮ := by
      simpa [K, v, J] using
        hB.spectralSubspace_eq_orthogonal_span_eigenvectorBasis hn
          (I := J) (k := k) (by simp [J])
          (by
            intro j hjne
            exact hB_distinct j hjne)
    have hQeq : hB.spectralProjection hn J u = Kᗮ.starProjection u := by
      simp [spectralProjection, hsubB, K]
    have hcomp_apply :
        ((hB.spectralProjection hn J).toContinuousLinearMap.comp
          (hA.spectralProjection hn I).toContinuousLinearMap) u =
            hB.spectralProjection hn J u := by
      change hB.spectralProjection hn J (hA.spectralProjection hn I u) =
        hB.spectralProjection hn J u
      rw [hPu]
    have hu_norm : ‖u‖ = 1 := by
      simp [u]
    have happ_le :
        ‖hB.spectralProjection hn J u‖ ≤
          ‖(hB.spectralProjection hn J).toContinuousLinearMap.comp
            (hA.spectralProjection hn I).toContinuousLinearMap‖ := by
      have hle :=
        ((hB.spectralProjection hn J).toContinuousLinearMap.comp
          (hA.spectralProjection hn I).toContinuousLinearMap).le_opNorm u
      rw [hcomp_apply] at hle
      simpa [hu_norm] using hle
    calc
      ‖Kᗮ.starProjection u‖ = ‖hB.spectralProjection hn J u‖ := by rw [hQeq]
      _ ≤ ‖(hB.spectralProjection hn J).toContinuousLinearMap.comp
            (hA.spectralProjection hn I).toContinuousLinearMap‖ := happ_le
      _ ≤ eps / (δ / 2) := hproj_bound
      _ = 2 * eps / δ := by
        field_simp [hδ.ne']
end LinearMap.IsSymmetric
