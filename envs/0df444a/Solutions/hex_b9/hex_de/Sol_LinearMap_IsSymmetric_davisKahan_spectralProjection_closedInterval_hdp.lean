-- Prove2me | solution 1 for LinearMap.IsSymmetric.davisKahan_spectralProjection_closedInterval_hdp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:28:09.429514+00:00
-- url     : https://prove2.me/submissions/f2dcb0e2-7422-4a5b-a1a0-79089369af28

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
import Theorems.hex_a3.hex_3a.Thm_LinearMap_IsSymmetric_davisKahan_spectralProjection_centered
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
theorem _root_.solution {n : ℕ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hn : finrank 𝕜 E = n)
    {J : Set ℝ} {c r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    (hsep : Set.SeparatedBy δ (Set.Icc (c - r) (c + r)) J) :
    ‖(hB.spectralProjection hn J).toContinuousLinearMap.comp
        (hA.spectralProjection hn (Set.Icc (c - r) (c + r))).toContinuousLinearMap‖ ≤
      ‖(A - B).toContinuousLinearMap‖ / δ := by
  refine davisKahan_spectralProjection_centered (A := A) (B := B) (hA := hA) (hB := hB)
    (hn := hn) (I := Set.Icc (c - r) (c + r)) (J := J) (c := c) (r := r)
    (δ := δ) hr hδ ?_ ?_
  · intro i hi
    have h := (Set.mem_Icc_iff_abs_le (x := c)
      (y := hA.eigenvalues hn i) (z := r)).mpr hi
    simpa [abs_sub_comm] using h
  · intro j hj
    let y : ℝ := hB.eigenvalues hn j
    have hleft_mem : c - r ∈ Set.Icc (c - r) (c + r) := by
      constructor
      · rfl
      · linarith
    have hright_mem : c + r ∈ Set.Icc (c - r) (c + r) := by
      constructor
      · linarith
      · rfl
    have hleft_sep : δ ≤ |(c - r) - y| := hsep hleft_mem hj
    have hright_sep : δ ≤ |(c + r) - y| := hsep hright_mem hj
    by_cases hyleft : y < c - r
    · have hyc : |y - c| = c - y := by
        rw [abs_of_nonpos (sub_nonpos.mpr (hyleft.le.trans (sub_le_self c hr)))]
        ring
      have hleft_abs : |(c - r) - y| = (c - r) - y := by
        rw [abs_of_nonneg]
        exact sub_nonneg.mpr hyleft.le
      rw [hleft_abs] at hleft_sep
      rw [hyc]
      linarith
    · by_cases hyright : c + r < y
      · have hyc : |y - c| = y - c := by
          rw [abs_of_nonneg]
          exact sub_nonneg.mpr ((le_add_of_nonneg_right hr).trans hyright.le)
        have hright_abs : |(c + r) - y| = y - (c + r) := by
          rw [abs_of_nonpos (sub_nonpos.mpr hyright.le)]
          ring
        rw [hright_abs] at hright_sep
        rw [hyc]
        linarith
      · have hyI : y ∈ Set.Icc (c - r) (c + r) :=
          ⟨le_of_not_gt hyleft, le_of_not_gt hyright⟩
        have hzero : δ ≤ |y - y| := hsep hyI hj
        simp at hzero
        nlinarith
end LinearMap.IsSymmetric
