-- Prove2me | solution 1 for Spinor.basisScalingLinearEquiv_two_update
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:02:04.136046+00:00
-- url     : https://prove2.me/submissions/00738316-7b5d-4ddc-a2a1-eea67d0a9868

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
    (b : Module.Basis ι K W) {i j : ι} (hij : i ≠ j) (a : Kˣ) :
    basisScalingLinearEquiv (K := K) (W := W) b
        (Function.update (Function.update (fun _ => (1 : Kˣ)) i a) j a⁻¹) =
      lineScalingLinearEquiv (f := b.coord i) (w := b i)
          (by simp [Module.Basis.coord_apply]) a *
        lineScalingLinearEquiv (f := b.coord j) (w := b j)
          (by simp [Module.Basis.coord_apply]) a⁻¹ := by
  apply b.ext'
  intro k
  by_cases hki : k = i
  · subst hki
    rw [basisScalingLinearEquiv_apply_basis]
    simp [lineScalingLinearEquiv_apply, Module.Basis.coord_apply, hij]
    symm
    calc
      b k + (((a : K) - 1 : K) • b k) = (((1 : K) + ((a : K) - 1)) : K) • b k := by
        rw [add_smul, one_smul]
      _ = (a : K) • b k := by
        congr 1
        ring
  · by_cases hkj : k = j
    · subst hkj
      rw [basisScalingLinearEquiv_apply_basis]
      simp [lineScalingLinearEquiv_apply, Module.Basis.coord_apply, hij, hki]
      symm
      calc
        b k + ((((a : K)⁻¹) - 1 : K) • b k) =
            (((1 : K) + (((a : K)⁻¹) - 1)) : K) • b k := by
              rw [add_smul, one_smul]
        _ = ((a : K)⁻¹) • b k := by
              congr 1
              ring
    · rw [basisScalingLinearEquiv_apply_basis]
      simp [lineScalingLinearEquiv_apply, Module.Basis.coord_apply, hij, hki, hkj]
end Spinor
