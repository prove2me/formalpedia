-- Prove2me | solution 1 for RMT.conjTranspose_mul_self_toEuclideanLin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:53:21.624802+00:00
-- url     : https://prove2.me/submissions/20b6b199-d4ac-465e-b26d-32957b39ae88

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (A.conjTranspose * A).toEuclideanLin =
      LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint A]
  simpa [Matrix.toEuclideanLin_eq_toLin_orthonormal] using Matrix.toLin_mul
    (v₁ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (v₂ := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis)
    (v₃ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) A.conjTranspose A
end RMT
