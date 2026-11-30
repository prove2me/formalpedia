-- Prove2me | solution 1 for Spinor.pinLinearRepresentation_mapQ_span_singleton_eq_neg_id_of_quadratic_eq_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:03:59.384057+00:00
-- url     : https://prove2.me/submissions/ceb3a34c-7e87-4426-a2b4-703d9b89024a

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
import Theorems.hex_82.hex_4f.Thm_Spinor_pinLinearRepresentation_add_self_mem_span_singleton_of_quadratic_eq_neg_one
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
namespace Spinor
theorem _root_.solution
    (a : M) (hq : Q a = -1) :
    (R ∙ a).mapQ (R ∙ a)
      ((((pinLinearRepresentation (Q := Q)
          ⟨CliffordAlgebra.ι Q a, iota_mem_pinGroup_of_quadratic_eq_neg_one (Q := Q) a hq⟩) :
            M ≃ₗ[R] M) : M →ₗ[R] M))
      (pinLinearRepresentation_span_singleton_le_comap_of_quadratic_eq_neg_one (Q := Q) a hq) =
      (-1 : R) • LinearMap.id := by
  ext b
  apply (Submodule.Quotient.eq (R ∙ a)).mpr
  simpa [sub_eq_add_neg, add_assoc] using
    pinLinearRepresentation_add_self_mem_span_singleton_of_quadratic_eq_neg_one (Q := Q) a b hq
end Spinor
