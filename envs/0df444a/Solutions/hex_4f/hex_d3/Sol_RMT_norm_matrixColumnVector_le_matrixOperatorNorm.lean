-- Prove2me | solution 1 for RMT.norm_matrixColumnVector_le_matrixOperatorNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:57:54.285982+00:00
-- url     : https://prove2.me/submissions/9f4d379c-dfcd-496d-9b44-62e6d9245478

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_3e.hex_7a.Thm_RMT_matrixColumnVector_eq_toEuclideanLin_single
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply


attribute [local simp] RMT.randomMatrix_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    ‖matrixColumnVector A j‖ ≤ matrixOperatorNorm A := by
  let e : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have he : ‖e‖ = 1 := by
    simp [e]
  calc
    ‖matrixColumnVector A j‖ = ‖A.toEuclideanLin e‖ := by
      rw [matrixColumnVector_eq_toEuclideanLin_single A j]
    _ = ‖A.toEuclideanLin.toContinuousLinearMap e‖ := rfl
    _ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖e‖ :=
      A.toEuclideanLin.toContinuousLinearMap.le_opNorm e
    _ = matrixOperatorNorm A := by
      simp [matrixOperatorNorm, he]
end RMT
