-- Prove2me | solution 2 for NewtonianLipschitz.newtonianJacobianMatrix_swapYZ_entry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T03:53:11.686328+00:00
-- url     : https://prove2.me/submissions/ebd38995-b29c-4ff5-aa98-92cd9d38bd82

module
public import Definitions.hex_a4.hex_4b.Def_NewtonianLipschitz_JacobianSymmetries
public import Definitions.hex_d9.hex_b9.Def_NewtonianLipschitz_JacobianPermutations
public import Theorems.hex_43.hex_d0.Thm_NewtonianLipschitz_cycleIndex_zero
public import Theorems.hex_b1.hex_c7.Thm_NewtonianLipschitz_cycleIndex_one
public import Theorems.hex_a4.hex_a9.Thm_NewtonianLipschitz_cycleIndex_two
public import Theorems.hex_8c.hex_57.Thm_NewtonianLipschitz_cycleVec_zero
public import Theorems.hex_a7.hex_26.Thm_NewtonianLipschitz_cycleVec_one
public import Theorems.hex_a7.hex_46.Thm_NewtonianLipschitz_cycleVec_two
public import Theorems.hex_16.hex_79.Thm_NewtonianLipschitz_swapYZIndex_zero
public import Theorems.hex_4f.hex_82.Thm_NewtonianLipschitz_swapYZIndex_one
public import Theorems.hex_71.hex_77.Thm_NewtonianLipschitz_swapYZIndex_two
public import Theorems.hex_64.hex_d5.Thm_NewtonianLipschitz_swapYZVec_zero
public import Theorems.hex_0d.hex_cf.Thm_NewtonianLipschitz_swapYZVec_one
public import Theorems.hex_ef.hex_7b.Thm_NewtonianLipschitz_swapYZVec_two
public import Theorems.hex_a9.hex_cf.Thm_NewtonianLipschitz_euclideanRadius_swapYZVec
public import Theorems.hex_ba.hex_a4.Thm_NewtonianLipschitz_coordinateAbs_apply
public import Theorems.hex_a2.hex_2d.Thm_NewtonianLipschitz_newtonianJacobianMatrix_entry
public import Theorems.hex_db.hex_93.Thm_NewtonianLipschitz_normalizedVector_one
public import Theorems.hex_d1.hex_0f.Thm_NewtonianLipschitz_normalizedVector_two
public import Theorems.hex_cc.hex_48.Thm_NewtonianLipschitz_normalizedVector_zero
public import Theorems.hex_2a.hex_04.Thm_NewtonianLipschitz_ofLp_toPhysicalVec3
public import Theorems.hex_a2.hex_de.Thm_NewtonianLipschitz_toPhysicalVec3_apply
public import Theorems.hex_66.hex_95.Thm_NewtonianLipschitz_toPhysicalVec3_zero
attribute [local simp] NewtonianLipschitz.coordinateAbs_apply
attribute [local simp] NewtonianLipschitz.normalizedVector_one
attribute [local simp] NewtonianLipschitz.normalizedVector_two
attribute [local simp] NewtonianLipschitz.normalizedVector_zero
attribute [local simp] NewtonianLipschitz.ofLp_toPhysicalVec3
attribute [local simp] NewtonianLipschitz.toPhysicalVec3_apply
attribute [local simp] NewtonianLipschitz.toPhysicalVec3_zero


attribute [local simp] NewtonianLipschitz.cycleIndex_zero
attribute [local simp] NewtonianLipschitz.cycleIndex_one
attribute [local simp] NewtonianLipschitz.cycleIndex_two
attribute [local simp] NewtonianLipschitz.cycleVec_zero
attribute [local simp] NewtonianLipschitz.cycleVec_one
attribute [local simp] NewtonianLipschitz.cycleVec_two
attribute [local simp] NewtonianLipschitz.swapYZIndex_zero
attribute [local simp] NewtonianLipschitz.swapYZIndex_one
attribute [local simp] NewtonianLipschitz.swapYZIndex_two
attribute [local simp] NewtonianLipschitz.swapYZVec_zero
attribute [local simp] NewtonianLipschitz.swapYZVec_one
attribute [local simp] NewtonianLipschitz.swapYZVec_two

set_option autoImplicit true
@[expose] public section
public section
open NewtonianLipschitz
namespace NewtonianLipschitz
theorem _root_.solution
    (μ : ℝ) (x : Vec3) (i j : Fin 3) :
    newtonianJacobianMatrix μ (swapYZVec x) i j =
      newtonianJacobianMatrix μ x (swapYZIndex i) (swapYZIndex j) := by
  rw [newtonianJacobianMatrix_entry μ (swapYZVec x) i j,
    newtonianJacobianMatrix_entry μ x (swapYZIndex i) (swapYZIndex j),
    euclideanRadius_swapYZVec]
  fin_cases i <;> fin_cases j <;>
    simp [swapYZIndex, swapYZVec]
end NewtonianLipschitz
