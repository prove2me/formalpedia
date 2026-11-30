-- Prove2me | solution 1 for Spinor.splitCliffordAction_list_prod_unit_eq_exteriorMap_prod_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:22:57.264873+00:00
-- url     : https://prove2.me/submissions/bbb6db59-d4a6-4117-bd2a-4d2a36e6e4d4

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map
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
    {α : Type*} {W : Submodule K V} [FiniteDimensional K W]
    (L : List α)
    (x : α → (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ)
    (e : α → W ≃ₗ[K] W)
    (hx : ∀ a,
      splitCliffordAction (K := K) W
          ((x a : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
            CliffordAlgebra (QuadraticForm.dualProd K W)) =
        (ExteriorAlgebra.map ((e a : W →ₗ[K] W))).toLinearMap) :
    splitCliffordAction (K := K) W
        ((((L.map x).prod : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
          CliffordAlgebra (QuadraticForm.dualProd K W))) =
      (ExteriorAlgebra.map
        ((((L.map e).prod : W ≃ₗ[K] W) : W →ₗ[K] W))).toLinearMap := by
  induction L with
  | nil =>
      ext x
      simp [ExteriorAlgebra.map_id]
  | cons a L ih =>
      simp only [List.map_cons, List.prod_cons]
      simp only [Units.val_mul]
      rw [map_mul, hx, ih]
      let eL : W ≃ₗ[K] W := (L.map e).prod
      let ea : W ≃ₗ[K] W := e a
      change
        (ExteriorAlgebra.map (ea : W →ₗ[K] W)).toLinearMap.comp
            (ExteriorAlgebra.map (eL : W →ₗ[K] W)).toLinearMap =
          (ExteriorAlgebra.map ((eL ≪≫ₗ ea : W ≃ₗ[K] W) : W →ₗ[K] W)).toLinearMap
      apply LinearMap.ext
      intro y
      change
        (AlgHom.comp
          (ExteriorAlgebra.map (ea : W →ₗ[K] W))
          (ExteriorAlgebra.map (eL : W →ₗ[K] W))) y =
        (ExteriorAlgebra.map ((eL ≪≫ₗ ea : W ≃ₗ[K] W) : W →ₗ[K] W)) y
      rw [ExteriorAlgebra.map_comp_map]
      have hcomp :
          LinearMap.comp (ea : W →ₗ[K] W) (eL : W →ₗ[K] W) =
            ((eL ≪≫ₗ ea : W ≃ₗ[K] W) : W →ₗ[K] W) := rfl
      rw [hcomp]
end Spinor
