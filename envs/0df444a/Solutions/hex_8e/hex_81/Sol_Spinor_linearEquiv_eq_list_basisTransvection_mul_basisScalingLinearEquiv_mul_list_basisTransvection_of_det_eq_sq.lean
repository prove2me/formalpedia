-- Prove2me | solution 1 for Spinor.linearEquiv_eq_list_basisTransvection_mul_basisScalingLinearEquiv_mul_list_basisTransvection_of_det_eq_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:04:35.660059+00:00
-- url     : https://prove2.me/submissions/1d94fcf0-9697-48c2-9b81-fd82a3ee68d0

import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Transvection.Basic
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff



set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) [Invertible (2 : K)] [FiniteDimensional K V]
variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution
    (b : Module.Basis ι K W) (e : W ≃ₗ[K] W) (u : Kˣ)
    (hdet : LinearEquiv.det e = u ^ 2) :
    ∃ (L L' : List (Matrix.TransvectionStruct ι K)) (t : ι → Kˣ),
      (∏ j, t j) = u ^ 2 ∧
      e =
        (L.map (basisTransvectionLinearEquiv (K := K) (W := W) b)).prod *
          basisScalingLinearEquiv (K := K) (W := W) b t *
          (L'.map (basisTransvectionLinearEquiv (K := K) (W := W) b)).prod := by
  let M : Matrix ι ι K := LinearMap.toMatrix b b (e : W →ₗ[K] W)
  rcases Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M with
    ⟨L, L', D, hM⟩
  have hMdet : Matrix.det M = (u : K) ^ 2 := by
    calc
      Matrix.det M = LinearMap.det (e : W →ₗ[K] W) := by
        simpa [M] using (LinearMap.det_toMatrix b (e : W →ₗ[K] W))
      _ = (u : K) ^ 2 := by
        simpa [LinearEquiv.coe_det] using congrArg (fun z : Kˣ => (z : K)) hdet
  have hdiagdet : Matrix.det (Matrix.diagonal D) = (u : K) ^ 2 := by
    rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.TransvectionStruct.det_toMatrix_prod,
      Matrix.TransvectionStruct.det_toMatrix_prod, one_mul] at hMdet
    simpa using hMdet
  have hdiagdet_ne_zero : Matrix.det (Matrix.diagonal D) ≠ 0 := by
    rw [hdiagdet]
    exact pow_ne_zero 2 u.ne_zero
  have hDne : ∀ j, D j ≠ 0 := by
    intro j hj
    apply hdiagdet_ne_zero
    rw [Matrix.det_diagonal, Finset.prod_eq_zero_iff]
    exact ⟨j, Finset.mem_univ j, hj⟩
  let t : ι → Kˣ := fun j => Units.mk0 (D j) (hDne j)
  have htprod : (∏ j, t j) = u ^ 2 := by
    apply Units.ext
    simpa [t, Matrix.det_diagonal] using hdiagdet
  refine ⟨L, L', t, htprod, ?_⟩
  apply LinearEquiv.toLinearMap_injective
  apply (LinearMap.toMatrix b b).injective
  calc
    LinearMap.toMatrix b b (e : W →ₗ[K] W) = M := by rfl
    _ = (L.map Matrix.TransvectionStruct.toMatrix).prod * Matrix.diagonal D *
          (L'.map Matrix.TransvectionStruct.toMatrix).prod := hM
    _ = LinearMap.toMatrix b b
          ((((L.map (basisTransvectionLinearEquiv (K := K) (W := W) b)).prod : W ≃ₗ[K] W) *
              basisScalingLinearEquiv (K := K) (W := W) b t *
              ((L'.map (basisTransvectionLinearEquiv (K := K) (W := W) b)).prod : W ≃ₗ[K] W)) :
            W ≃ₗ[K] W) := by
          have hdiag :
              LinearMap.toMatrix b b
                  ((basisScalingLinearEquiv (K := K) (W := W) b t : W ≃ₗ[K] W) : W →ₗ[K] W) =
                Matrix.diagonal D := by
            rw [basisScalingLinearEquiv_toMatrix]
            ext i j
            by_cases hij : i = j
            · subst hij
              simp [Matrix.diagonal, t]
            · simp [Matrix.diagonal, hij, t]
          simpa [LinearMap.toMatrix_mul,
            list_prod_basisTransvectionLinearEquiv_toMatrix (K := K) (W := W) (b := b),
            hdiag, Matrix.mul_assoc]
end Spinor
