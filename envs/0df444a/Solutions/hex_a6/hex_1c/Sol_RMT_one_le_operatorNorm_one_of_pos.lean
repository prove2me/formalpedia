-- Prove2me | solution 1 for RMT.one_le_operatorNorm_one_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:57:30.712706+00:00
-- url     : https://prove2.me/submissions/dba1a404-2275-46c0-8af5-5a9d49ec63c3

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_21.hex_99.Thm_RMT_toEuclideanCLM_one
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
theorem _root_.solution {n : ℕ} (hn : 0 < n) :
    1 ≤ HansonWright.operatorNorm (1 : Matrix (Fin n) (Fin n) ℝ) := by
  unfold HansonWright.operatorNorm
  let i : Fin n := ⟨0, hn⟩
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have happly :
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (1 : Matrix (Fin n) (Fin n) ℝ) e = e := by
    rw [toEuclideanCLM_one]
    rfl
  have hle :=
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (1 : Matrix (Fin n) (Fin n) ℝ)).le_opNorm e
  rw [happly, he, mul_one] at hle
  exact hle
end RMT
