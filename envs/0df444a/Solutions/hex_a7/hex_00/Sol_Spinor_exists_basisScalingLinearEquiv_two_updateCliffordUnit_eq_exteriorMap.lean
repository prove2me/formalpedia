-- Prove2me | solution 1 for Spinor.exists_basisScalingLinearEquiv_two_updateCliffordUnit_eq_exteriorMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:25:49.614102+00:00
-- url     : https://prove2.me/submissions/40867bab-2418-4ca4-9e60-1cf92b03a1a7

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Theorems.hex_da.hex_a9.Thm_Spinor_splitCliffordAction_list_prod_basisTransvectionCliffordUnit_eq_exteriorMap_prod
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_55.hex_ce.Thm_Spinor_basisScalingLinearEquiv_two_update_eq_transvection_four
import Theorems.hex_97.hex_01.Thm_Spinor_basisTransvectionCliffordUnit_mem_even
import Theorems.hex_49.hex_d5.Thm_Spinor_basisTransvectionCliffordUnit_mem_unitary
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
    {ι : Type*} {W : Submodule K V} [FiniteDimensional K W] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) {i j : ι} (hij : i ≠ j) (a : Kˣ) :
    ∃ x : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ,
      ((x : CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
          unitary (CliffordAlgebra (QuadraticForm.dualProd K W)) ∧
      ((x : CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
          CliffordAlgebra.even (QuadraticForm.dualProd K W) ∧
      splitCliffordAction (K := K) W
          (x : CliffordAlgebra (QuadraticForm.dualProd K W)) =
        (ExteriorAlgebra.map
          ((basisScalingLinearEquiv (K := K) (W := W) b
              (Function.update (Function.update (fun _ => (1 : Kˣ)) i a) j a⁻¹) :
              W ≃ₗ[K] W) : W →ₗ[K] W)).toLinearMap := by
  let t1 : Matrix.TransvectionStruct ι K := ⟨i, j, hij, (a : K) - 1⟩
  let t2 : Matrix.TransvectionStruct ι K := ⟨j, i, hij.symm, (1 : K)⟩
  let t3 : Matrix.TransvectionStruct ι K := ⟨i, j, hij, (a : K)⁻¹ - 1⟩
  let t4 : Matrix.TransvectionStruct ι K := ⟨j, i, hij.symm, -((a : K))⟩
  let L : List (Matrix.TransvectionStruct ι K) := [t1, t2, t3, t4]
  let x : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ :=
    basisTransvectionCliffordUnit (K := K) (W := W) b t1 *
      basisTransvectionCliffordUnit (K := K) (W := W) b t2 *
      basisTransvectionCliffordUnit (K := K) (W := W) b t3 *
      basisTransvectionCliffordUnit (K := K) (W := W) b t4
  refine ⟨x, ?_, ?_, ?_⟩
  · change
      (((basisTransvectionCliffordUnit (K := K) (W := W) b t1 *
          basisTransvectionCliffordUnit (K := K) (W := W) b t2 *
          basisTransvectionCliffordUnit (K := K) (W := W) b t3 *
          basisTransvectionCliffordUnit (K := K) (W := W) b t4 :
          (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
        CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
        unitary (CliffordAlgebra (QuadraticForm.dualProd K W))
    simpa [x, Units.val_mul, mul_assoc] using
      (Submonoid.mul_mem
        (unitary (CliffordAlgebra (QuadraticForm.dualProd K W)))
        (basisTransvectionCliffordUnit_mem_unitary (K := K) (W := W) b t1)
        (Submonoid.mul_mem
          (unitary (CliffordAlgebra (QuadraticForm.dualProd K W)))
          (basisTransvectionCliffordUnit_mem_unitary (K := K) (W := W) b t2)
          (Submonoid.mul_mem
            (unitary (CliffordAlgebra (QuadraticForm.dualProd K W)))
            (basisTransvectionCliffordUnit_mem_unitary (K := K) (W := W) b t3)
            (basisTransvectionCliffordUnit_mem_unitary (K := K) (W := W) b t4))))
  · change
      (((basisTransvectionCliffordUnit (K := K) (W := W) b t1 *
          basisTransvectionCliffordUnit (K := K) (W := W) b t2 *
          basisTransvectionCliffordUnit (K := K) (W := W) b t3 *
          basisTransvectionCliffordUnit (K := K) (W := W) b t4 :
          (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
        CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
        CliffordAlgebra.even (QuadraticForm.dualProd K W)
    simpa [x, Units.val_mul, mul_assoc] using
      ((CliffordAlgebra.even (QuadraticForm.dualProd K W)).mul_mem
        (basisTransvectionCliffordUnit_mem_even (K := K) (W := W) b t1)
        ((CliffordAlgebra.even (QuadraticForm.dualProd K W)).mul_mem
          (basisTransvectionCliffordUnit_mem_even (K := K) (W := W) b t2)
          ((CliffordAlgebra.even (QuadraticForm.dualProd K W)).mul_mem
            (basisTransvectionCliffordUnit_mem_even (K := K) (W := W) b t3)
            (basisTransvectionCliffordUnit_mem_even (K := K) (W := W) b t4))))
  · have ht1 :
        basisTransvectionLinearEquiv (K := K) (W := W) b t1 =
          LinearEquiv.transvection (f := -(b.coord j)) (v := (((1 : K) - (a : K)) • b i))
            (by simp [Module.Basis.coord_apply, Module.Basis.repr_self_apply, hij]) := by
      ext x
      simp [t1, basisTransvectionLinearEquiv, LinearMap.transvection.apply, sub_eq_add_neg,
        smul_smul, mul_assoc, mul_left_comm, mul_comm]
      rw [← neg_smul]
      congr 1
      ring
    have ht2 :
        basisTransvectionLinearEquiv (K := K) (W := W) b t2 =
          LinearEquiv.transvection (f := -(b.coord i)) (v := ((-1 : K) • b j))
            (by simp [Module.Basis.coord_apply, Module.Basis.repr_self_apply, hij]) := by
      ext x
      simp [t2, basisTransvectionLinearEquiv, LinearMap.transvection.apply, sub_eq_add_neg,
        smul_smul, mul_assoc, mul_left_comm, mul_comm]
    have ht3 :
        basisTransvectionLinearEquiv (K := K) (W := W) b t3 =
          LinearEquiv.transvection (f := -(b.coord j)) (v := (((1 : K) - (a : K)⁻¹) • b i))
            (by simp [Module.Basis.coord_apply, Module.Basis.repr_self_apply, hij]) := by
      ext x
      simp [t3, basisTransvectionLinearEquiv, LinearMap.transvection.apply, sub_eq_add_neg,
        smul_smul, mul_assoc, mul_left_comm, mul_comm]
      rw [← neg_smul]
      congr 1
      ring
    have ht4 :
        basisTransvectionLinearEquiv (K := K) (W := W) b t4 =
          LinearEquiv.transvection (f := -(b.coord i)) (v := ((a : K) • b j))
            (by simp [Module.Basis.coord_apply, Module.Basis.repr_self_apply, hij]) := by
      ext x
      simp [t4, basisTransvectionLinearEquiv, LinearMap.transvection.apply, sub_eq_add_neg,
        smul_smul, mul_assoc, mul_left_comm, mul_comm]
    have hL :
        (L.map (basisTransvectionLinearEquiv (K := K) (W := W) b)).prod =
          basisScalingLinearEquiv (K := K) (W := W) b
            (Function.update (Function.update (fun _ => (1 : Kˣ)) i a) j a⁻¹) := by
      rw [show L = [t1, t2, t3, t4] by rfl]
      rw [basisScalingLinearEquiv_two_update_eq_transvection_four
        (K := K) (W := W) (b := b) (i := i) (j := j) hij a]
      simpa [ht1, ht2, ht3, ht4, mul_assoc]
    have hx :
        x = (L.map (basisTransvectionCliffordUnit (K := K) (W := W) b)).prod := by
      simp [x, L, mul_assoc]
    rw [hx]
    rw [splitCliffordAction_list_prod_basisTransvectionCliffordUnit_eq_exteriorMap_prod
      (K := K) (V := V) (W := W) b L]
    simpa [hL]
end Spinor
