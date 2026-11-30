-- Prove2me | solution 1 for RMT.upperTriangleQuadraticCoeff_sq_le_four_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:58:09.531856+00:00
-- url     : https://prove2.me/submissions/1c3e8757-6537-41e8-978e-b0fb137f608c

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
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
theorem _root_.solution {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (p : UpperTriangleIndex n) :
    upperTriangleQuadraticCoeff x p ^ 2 ≤ 4 * (x p.val.2 * x p.val.1) ^ 2 := by
  by_cases hp : p.val.1 = p.val.2
  · simp [upperTriangleQuadraticCoeff, hp]
    nlinarith [sq_nonneg (x p.val.2 * x p.val.1)]
  · simp [upperTriangleQuadraticCoeff, hp]
    ring_nf
    exact le_rfl
end RMT
