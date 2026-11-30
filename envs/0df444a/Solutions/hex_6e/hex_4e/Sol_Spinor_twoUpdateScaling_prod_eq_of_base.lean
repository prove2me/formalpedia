-- Prove2me | solution 1 for Spinor.twoUpdateScaling_prod_eq_of_base
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:04:34.556716+00:00
-- url     : https://prove2.me/submissions/2b524319-0f78-4394-9088-95e4901ded6f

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
    (i : ι) (t : ι → Kˣ)
    (hbase : t i = (Finset.univ.erase i).prod fun j => (t j)⁻¹) :
    ((Finset.univ.erase i).prod fun j =>
        Function.update (Function.update (1 : ι → Kˣ) j (t j)) i (t j)⁻¹) = t := by
  funext k
  apply Units.ext
  by_cases hki : k = i
  · subst k
    have hval :
        ((Finset.univ.erase i).prod fun j =>
            (Function.update (Function.update (1 : ι → Kˣ) j (t j)) i (t j)⁻¹) i) =
          (Finset.univ.erase i).prod fun j => (t j)⁻¹ := by
      apply Finset.prod_congr rfl
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [Function.update, hji]
    simpa [hval] using congrArg (fun u : Kˣ => (u : K)) hbase.symm
  · have hk : k ∈ Finset.univ.erase i := by simp [hki]
    have hsingle :
        ((Finset.univ.erase i).prod fun j =>
          (Function.update (Function.update (1 : ι → Kˣ) j (t j)) i (t j)⁻¹) k) =
            (Function.update (Function.update (1 : ι → Kˣ) k (t k)) i (t k)⁻¹) k := by
      apply Finset.prod_eq_single_of_mem k hk
      intro j hj hjk
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hkj : k ≠ j := fun h => hjk h.symm
      simp [Function.update, hki, hji, hkj]
    simpa [hsingle, Function.update, hki]
end Spinor
