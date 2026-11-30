-- Prove2me | solution 1 for Spinor.pinLinearRepresentation_apply_iota_of_dualProd_neg_dual_eq_one_primal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:21:26.283329+00:00
-- url     : https://prove2.me/submissions/18462bbe-f6fe-4ae2-aebe-d18953f2f29d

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
import Theorems.hex_77.hex_c8.Thm_Spinor_pinLinearRepresentation_apply_iota_of_dualProd_neg_dual_eq_one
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
variable {K : Type*} [CommRing K]
variable {W : Type*} [AddCommGroup W] [Module K W]
variable [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution
    (f : Module.Dual K W) (w : W) (hf : f w = 1) :
    pinLinearRepresentation (Q := QuadraticForm.dualProd K W)
        (pinIotaOfQuadraticEqNegOne (Q := QuadraticForm.dualProd K W) (-f, w)
          (by simp [QuadraticForm.dualProd, hf]))
        (0, w) =
      (-f, 0) := by
  rw [pinLinearRepresentation_apply_iota_of_dualProd_neg_dual_eq_one (f := f) (w := w) hf
    (d := 0) (u := w)]
  ext <;> simp [hf]
end Spinor
