-- Prove2me | solution 1 for Spinor.dualProdSpecialOrthogonalOf_basisScalingLinearEquiv_two_update_eq_transvection_four
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:04:49.616789+00:00
-- url     : https://prove2.me/submissions/a80c0268-2fab-4f7b-aba6-c4acd65abd2c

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
import Theorems.hex_23.hex_dd.Thm_Spinor_dualProdSpecialOrthogonalOf_complementaryLineScalings_eq_transvection_four
import Theorems.hex_73.hex_77.Thm_Spinor_basisScalingLinearEquiv_two_update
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
    dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (basisScalingLinearEquiv (K := K) (W := W) b
          (Function.update (Function.update (fun _ => (1 : Kˣ)) i a) j a⁻¹)) =
      dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (LinearEquiv.transvection (f := -(b.coord j)) (v := (((1 : K) - (a : K)) • b i))
          (by simp [Module.Basis.coord_apply, Module.Basis.repr_self_apply, hij])) *
      dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (LinearEquiv.transvection (f := -(b.coord i)) (v := ((-1 : K) • b j))
          (by simp [Module.Basis.coord_apply, Module.Basis.repr_self_apply, hij])) *
      dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (LinearEquiv.transvection (f := -(b.coord j)) (v := (((1 : K) - (a : K)⁻¹) • b i))
          (by simp [Module.Basis.coord_apply, Module.Basis.repr_self_apply, hij])) *
      dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (LinearEquiv.transvection (f := -(b.coord i)) (v := ((a : K) • b j))
          (by simp [Module.Basis.coord_apply, Module.Basis.repr_self_apply, hij])) := by
  rw [basisScalingLinearEquiv_two_update (K := K) (W := W) (b := b) hij a]
  simpa [Module.Basis.coord_apply, Module.Basis.repr_self_apply, hij] using
    dualProdSpecialOrthogonalOf_complementaryLineScalings_eq_transvection_four
      (K := K) (W := W)
      (f := b.coord i) (g := b.coord j) (w := b i) (u := b j)
      (by simp [Module.Basis.coord_apply])
      (by simp [Module.Basis.coord_apply])
      (by simp [Module.Basis.coord_apply, Module.Basis.repr_self_apply, hij])
      (by simp [Module.Basis.coord_apply, Module.Basis.repr_self_apply, hij]) a
end Spinor
