-- Prove2me | solution 1 for Spinor.splitCliffordAction_spinIotaPairOfQuadraticEqNegOne_apply_one_lineScaling
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:23:53.34694+00:00
-- url     : https://prove2.me/submissions/6752d036-8a01-4f77-a1ed-c515326ce86b

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Theorems.hex_dd.hex_53.Thm_P2M_Spinor_contractionAction___155983731a78
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_88.hex_52.Thm_Spinor_evenSplitSpin_smul_def
import Theorems.hex_40.hex_d9.Thm_Spinor_oddSplitSpin_smul_def
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.coe_basisTransvectionSpinOfDistinctAux
attribute [local simp] Spinor.evenSplitSpin_smul_def
attribute [local simp] Spinor.oddSplitSpin_smul_def
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff



set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
variable {Q : QuadraticForm K V} {W : Submodule K V}
variable [FiniteDimensional K V]
variable {U : Submodule K V}
omit [FiniteDimensional K V]
namespace Spinor
theorem _root_.solution
    {W : Submodule K V} [FiniteDimensional K W]
    (f : Module.Dual K W) (w : W) (hf : f w = 1) (a b : Kˣ) :
    splitCliffordAction (K := K) W
        (((spinIotaPairOfQuadraticEqNegOne (Q := QuadraticForm.dualProd K W)
            (-(((a : K)⁻¹) • f), (a : K) • w)
            (-(((b : K)⁻¹) • f), (b : K) • w)
            (by simp [QuadraticForm.dualProd, hf])
            (by simp [QuadraticForm.dualProd, hf]) : spinGroup (QuadraticForm.dualProd K W)) :
          CliffordAlgebra (QuadraticForm.dualProd K W))) 1 =
      (-(b / a : K)) • (1 : IsotropicExteriorModel (K := K) W) := by
  let x :
      Module.Dual K W × W := (-(((a : K)⁻¹) • f), (a : K) • w)
  let y :
      Module.Dual K W × W := (-(((b : K)⁻¹) • f), (b : K) • w)
  have hy1 : splitGeneratorAction (K := K) W y 1 = (b : K) • ExteriorAlgebra.ι K w := by
    have hcontr :
        contractionAction (K := K) W (-(((b : K)⁻¹) • f)) (1 : IsotropicExteriorModel (K := K) W) =
          0 := by
      simpa using
        contractionAction_algebraMap (K := K) (W := W) (d := -(((b : K)⁻¹) • f)) (r := (1 : K))
    rw [show splitGeneratorAction (K := K) W y 1 =
        contractionAction (K := K) W (-(((b : K)⁻¹) • f)) 1 +
          wedgeAction (K := K) W ((b : K) • w) 1 by
          rfl]
    rw [hcontr, zero_add, wedgeAction_apply]
    simp [Algebra.smul_def]
  calc
    splitCliffordAction (K := K) W
        (((spinIotaPairOfQuadraticEqNegOne (Q := QuadraticForm.dualProd K W)
            (-(((a : K)⁻¹) • f), (a : K) • w)
            (-(((b : K)⁻¹) • f), (b : K) • w)
            (by simp [QuadraticForm.dualProd, hf])
            (by simp [QuadraticForm.dualProd, hf]) : spinGroup (QuadraticForm.dualProd K W)) :
          CliffordAlgebra (QuadraticForm.dualProd K W))) 1
      = splitGeneratorAction (K := K) W x
          (splitGeneratorAction (K := K) W y 1) := by
            simp [x, y, coe_spinIotaPairOfQuadraticEqNegOne, splitCliffordAction_apply_ι, map_mul]
  _ = splitGeneratorAction (K := K) W x ((b : K) • ExteriorAlgebra.ι K w) := by
        rw [hy1]
  _ = (-(b / a : K)) • (1 : IsotropicExteriorModel (K := K) W) := by
        have hsingle_zero :
            wedgeAction (K := K) W ((a : K) • w) (ExteriorAlgebra.ι K w) = 0 := by
          rw [wedgeAction_apply]
          simp [Algebra.smul_def, mul_assoc]
        have hwedge_zero :
            wedgeAction (K := K) W ((a : K) • w) ((b : K) • ExteriorAlgebra.ι K w) = 0 := by
          rw [map_smul, hsingle_zero, smul_zero]
        rw [show splitGeneratorAction (K := K) W x ((b : K) • ExteriorAlgebra.ι K w) =
            contractionAction (K := K) W (-(((a : K)⁻¹) • f))
                ((b : K) • ExteriorAlgebra.ι K w) +
              wedgeAction (K := K) W ((a : K) • w) ((b : K) • ExteriorAlgebra.ι K w) by
              rfl]
        rw [map_smul, contractionAction_ι, hwedge_zero, add_zero]
        simp [hf, Algebra.smul_def, div_eq_mul_inv]
end Spinor
