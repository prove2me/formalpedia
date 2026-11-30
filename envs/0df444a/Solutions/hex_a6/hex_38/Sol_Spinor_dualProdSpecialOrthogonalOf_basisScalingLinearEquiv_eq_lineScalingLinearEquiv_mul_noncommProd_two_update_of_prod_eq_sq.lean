-- Prove2me | solution 1 for Spinor.dualProdSpecialOrthogonalOf_basisScalingLinearEquiv_eq_lineScalingLinearEquiv_mul_noncommProd_two_update_of_prod_eq_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:18:56.254209+00:00
-- url     : https://prove2.me/submissions/85ee0381-badd-4256-a7a3-dd171805c8f2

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
import Theorems.hex_10.hex_18.Thm_Spinor_basisScalingLinearEquiv_eq_lineScalingLinearEquiv_mul_noncommProd_two_update_of_prod_eq_sq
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
    (b : Module.Basis ι K W) (i : ι) (t : ι → Kˣ) (u : Kˣ)
    (hprod : (∏ j, t j) = u ^ 2) :
    dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (basisScalingLinearEquiv (K := K) (W := W) b t) =
      dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (lineScalingLinearEquiv (f := b.coord i) (w := b i)
          (by simp [Module.Basis.coord_apply]) (u ^ 2)) *
        (Finset.univ.erase i).noncommProd
          (fun j =>
            dualProdSpecialOrthogonalOfLinearEquiv (K := K)
              (basisScalingLinearEquiv (K := K) (W := W) b
                (Function.update (Function.update (1 : ι → Kˣ) j (t j)) i (t j)⁻¹)))
          (by
            intro j hj k hk hjk
            exact
              (basisScalingLinearEquiv_two_update_pairwise
                (K := K) (W := W) (b := b) (i := i) (t := t) hj hk hjk).map
                (dualProdSpecialOrthogonalOfLinearEquivHom (K := K) (W := W))) := by
  let H := dualProdSpecialOrthogonalOfLinearEquivHom (K := K) (W := W)
  have hpair :=
    basisScalingLinearEquiv_two_update_pairwise (K := K) (W := W) (b := b) (i := i) (t := t)
  calc
    dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (basisScalingLinearEquiv (K := K) (W := W) b t) =
      H (basisScalingLinearEquiv (K := K) (W := W) b t) := by rfl
    _ = H
          (lineScalingLinearEquiv (f := b.coord i) (w := b i)
            (by simp [Module.Basis.coord_apply]) (u ^ 2) *
            (Finset.univ.erase i).noncommProd
              (fun j =>
                basisScalingLinearEquiv (K := K) (W := W) b
                  (Function.update (Function.update (1 : ι → Kˣ) j (t j)) i (t j)⁻¹))
              hpair) := by
                rw [basisScalingLinearEquiv_eq_lineScalingLinearEquiv_mul_noncommProd_two_update_of_prod_eq_sq
                  (K := K) (W := W) (b := b) (i := i) (t := t) (u := u) hprod]
    _ = H (lineScalingLinearEquiv (f := b.coord i) (w := b i)
            (by simp [Module.Basis.coord_apply]) (u ^ 2)) *
          H ((Finset.univ.erase i).noncommProd
              (fun j =>
                basisScalingLinearEquiv (K := K) (W := W) b
                  (Function.update (Function.update (1 : ι → Kˣ) j (t j)) i (t j)⁻¹))
              hpair) := by
                rw [MonoidHom.map_mul]
    _ = dualProdSpecialOrthogonalOfLinearEquiv (K := K)
          (lineScalingLinearEquiv (f := b.coord i) (w := b i)
            (by simp [Module.Basis.coord_apply]) (u ^ 2)) *
          (Finset.univ.erase i).noncommProd
            (fun j =>
              dualProdSpecialOrthogonalOfLinearEquiv (K := K)
                (basisScalingLinearEquiv (K := K) (W := W) b
                  (Function.update (Function.update (1 : ι → Kˣ) j (t j)) i (t j)⁻¹)))
            (by
              intro j hj k hk hjk
              exact (hpair hj hk hjk).map H) := by
                simpa [H, dualProdSpecialOrthogonalOfLinearEquivHom_apply] using
                  (Finset.map_noncommProd (s := Finset.univ.erase i)
                    (f := fun j =>
                      basisScalingLinearEquiv (K := K) (W := W) b
                        (Function.update (Function.update (1 : ι → Kˣ) j (t j)) i (t j)⁻¹))
                    hpair (g := H))
end Spinor
