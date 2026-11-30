-- Prove2me | solution 1 for Matrix.loewner_eigenvalue_monotonicity_hdp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:47:28.280777+00:00
-- url     : https://prove2.me/submissions/ed2107f2-9a18-4ae6-adc5-7bc6fc39b202

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Definitions.hex_36.hex_b1.Def_SLT_MatrixInfra_MatCalc
import Theorems.hex_f1.hex_22.Thm_LinearMap_rayleighQuotient_mono_of_le
import Theorems.hex_64.hex_22.Thm_LinearMap_IsSymmetric_eigenvalues_le_rayleighQuotient_of_mem_leadingEigenSubspace
import Theorems.hex_44.hex_c7.Thm_LinearMap_IsSymmetric_finrank_leadingEigenSubspace
import Theorems.hex_f2.hex_f4.Thm_LinearMap_IsSymmetric_finrank_trailingEigenSubspace
import Theorems.hex_97.hex_59.Thm_LinearMap_IsSymmetric_rayleighQuotient_le_eigenvalues_of_mem_trailingEigenSubspace
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_89.hex_ba.Thm_Submodule_exists_ne_zero_mem_inf_of_finrank_lt_add_finrank
attribute [local simp] Matrix.singularValues_toEuclideanLin



set_option autoImplicit false
open scoped BigOperators ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator Topology
open MeasureTheory
open NormedSpace
open Module
open Filter
noncomputable section
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution
    {X Y : Matrix n n ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian) (hXY : X ≤ Y)
    (i : Fin (Fintype.card n)) :
    hX.eigenvaluesToEuclideanLin i ≤ hY.eigenvaluesToEuclideanLin i := by
  let hXlin : X.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hX
  let hYlin : Y.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hY
  let L : Submodule ℝ (EuclideanSpace ℝ n) :=
    hXlin.leadingEigenSubspace finrank_euclideanSpace (Nat.succ_le_of_lt i.2)
  let R : Submodule ℝ (EuclideanSpace ℝ n) :=
    hYlin.trailingEigenSubspace finrank_euclideanSpace i
  have hLdim : finrank ℝ L = i.1 + 1 := by
    simpa [L] using hXlin.finrank_leadingEigenSubspace finrank_euclideanSpace
      (Nat.succ_le_of_lt i.2)
  have hRdim : finrank ℝ R = Fintype.card n - i.1 := by
    simpa [R] using hYlin.finrank_trailingEigenSubspace finrank_euclideanSpace i
  have hdimlt : finrank ℝ (EuclideanSpace ℝ n) < finrank ℝ L + finrank ℝ R := by
    rw [finrank_euclideanSpace, hLdim, hRdim]
    omega
  obtain ⟨x, hxL, hxR, hx0⟩ :=
    Submodule.exists_ne_zero_mem_inf_of_finrank_lt_add_finrank L R hdimlt
  have hlin : X.toEuclideanLin ≤ Y.toEuclideanLin := by
    rw [LinearMap.le_def]
    have hpos : ((Y - X).toEuclideanLin).IsPositive := by
      exact Matrix.isPositive_toEuclideanLin_iff.mpr (Matrix.le_iff.mp hXY)
    convert hpos using 1
    ext v
    simp
  exact (hXlin.eigenvalues_le_rayleighQuotient_of_mem_leadingEigenSubspace
      finrank_euclideanSpace i hxL hx0).trans
    ((LinearMap.rayleighQuotient_mono_of_le hlin hx0).trans
      (hYlin.rayleighQuotient_le_eigenvalues_of_mem_trailingEigenSubspace
        finrank_euclideanSpace i hxR hx0))
end Matrix
