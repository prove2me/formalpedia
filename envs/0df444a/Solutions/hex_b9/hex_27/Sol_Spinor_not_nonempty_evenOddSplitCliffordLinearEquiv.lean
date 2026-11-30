-- Prove2me | solution 1 for Spinor.not_nonempty_evenOddSplitCliffordLinearEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:20:25.773841+00:00
-- url     : https://prove2.me/submissions/14288231-02c4-49cb-929e-fd523306e49d

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Theorems.hex_32.hex_f5.Thm_Spinor_exists_evenSplitCliffordParityProjector
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot



set_option autoImplicit false
open Spinor
open scoped DirectSum
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
variable [FiniteDimensional K V]
namespace Spinor
theorem _root_.solution (W : Submodule K V) :
    letI := evenSplitCliffordModule (K := K) W
    letI := oddSplitCliffordModule (K := K) W
    ¬ Nonempty
      (evenExteriorSubmodule (K := K) W ≃ₗ[CliffordAlgebra.even (QuadraticForm.dualProd K W)]
        oddExteriorSubmodule (K := K) W) := by
  classical
  letI := evenSplitCliffordModule (K := K) W
  letI := oddSplitCliffordModule (K := K) W
  intro hEq
  rcases hEq with ⟨f⟩
  obtain ⟨a, haEven, haOdd⟩ := exists_evenSplitCliffordParityProjector (K := K) (W := W)
  let hone : evenExteriorSubmodule (K := K) W := ⟨1, by
    refine (mem_evenExteriorSubmodule_of_mem_exteriorPower (K := K) (W := W)
      (n := 0) (x := (1 : IsotropicExteriorModel (K := K) W))) ?_ (by simp)
    change (1 : IsotropicExteriorModel (K := K) W) ∈
      (LinearMap.range (ExteriorAlgebra.ι K : W →ₗ[K] IsotropicExteriorModel (K := K) W) ^ 0)
    simp
  ⟩
  have hone_ne : hone ≠ 0 := by
    intro h
    have h' : (hone : IsotropicExteriorModel (K := K) W) = 0 := congrArg Subtype.val h
    exact one_ne_zero h'
  have hzero : f hone = 0 := by
    calc
      f hone = f (evenSplitCliffordAction (K := K) W a hone) := by rw [haEven hone]
      _ = oddSplitCliffordAction (K := K) W a (f hone) := by
            simpa [evenSplitClifford_smul_def, oddSplitClifford_smul_def] using
              (map_smulₛₗ f a hone)
      _ = 0 := haOdd (f hone)
  have hone_eq_zero : hone = 0 := by
    exact f.injective (by simpa using hzero)
  exact hone_ne hone_eq_zero
end Spinor
