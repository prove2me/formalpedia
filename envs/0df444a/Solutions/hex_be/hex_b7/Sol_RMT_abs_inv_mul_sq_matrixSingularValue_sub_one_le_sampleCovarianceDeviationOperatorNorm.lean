-- Prove2me | solution 1 for RMT.abs_inv_mul_sq_matrixSingularValue_sub_one_le_sampleCovarianceDeviationOperatorNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:56:07.671383+00:00
-- url     : https://prove2.me/submissions/70cbdc4a-7327-4c05-8aeb-f0958885d625

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_d2.hex_93.Thm_RMT_inner_sampleCovarianceDeviation_toEuclideanLin
import Theorems.hex_70.hex_be.Thm_RMT_abs_inner_toEuclideanLin_le_matrixOperatorNorm_mul_norm_sq
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hk : k < n) :
    |(m : ℝ)⁻¹ * matrixSingularValue A k ^ 2 - 1| ≤
      sampleCovarianceDeviationOperatorNorm A := by
  let T := A.toEuclideanLin
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    simp
  have hkfin : k < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa [hfin] using hk
  have heig :
      Module.End.HasEigenvalue (LinearMap.adjoint T ∘ₗ T) (T.singularValues k ^ 2) :=
    T.hasEigenvalue_adjoint_comp_self_sq_singularValues hkfin
  rcases heig.exists_hasEigenvector with ⟨v, hv⟩
  let r : ℝ := ‖v‖
  let y : EuclideanSpace ℝ (Fin n) := r⁻¹ • v
  have hv_ne : v ≠ 0 := hv.2
  have hr_pos : 0 < r := by
    dsimp [r]
    exact norm_pos_iff.mpr hv_ne
  have hy_norm : ‖y‖ = 1 := by
    dsimp [y]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    exact inv_mul_cancel₀ hr_pos.ne'
  have hy_eig : (LinearMap.adjoint T ∘ₗ T) y = (T.singularValues k ^ 2) • y := by
    calc
      (LinearMap.adjoint T ∘ₗ T) y
          = r⁻¹ • ((LinearMap.adjoint T ∘ₗ T) v) := by
            dsimp [y]
            rw [map_smul, map_smul]
      _ = r⁻¹ • ((T.singularValues k ^ 2) • v) := by
            rw [hv.apply_eq_smul]
      _ = (T.singularValues k ^ 2) • y := by
            dsimp [y]
            rw [smul_smul, smul_smul]
            congr 1
            ring
  have hinner_adjoint :
      inner ℝ ((LinearMap.adjoint T ∘ₗ T) y) y = ‖T y‖ ^ 2 := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  have hTy_sq : ‖T y‖ ^ 2 = matrixSingularValue A k ^ 2 := by
    calc
      ‖T y‖ ^ 2 = inner ℝ ((LinearMap.adjoint T ∘ₗ T) y) y := hinner_adjoint.symm
      _ = T.singularValues k ^ 2 := by
        rw [hy_eig, inner_smul_left, real_inner_self_eq_norm_sq, hy_norm]
        simp
      _ = matrixSingularValue A k ^ 2 := by
        rfl
  have hquad :=
    abs_inner_toEuclideanLin_le_matrixOperatorNorm_mul_norm_sq
      (sampleCovarianceDeviation A) y
  rw [inner_sampleCovarianceDeviation_toEuclideanLin, hTy_sq, hy_norm] at hquad
  simpa [sampleCovarianceDeviationOperatorNorm] using hquad
end RMT
