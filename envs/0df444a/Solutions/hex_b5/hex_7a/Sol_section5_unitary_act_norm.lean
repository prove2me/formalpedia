-- Prove2me | solution 1 for section5_unitary_act_norm
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:20:44.382438+00:00
-- url     : https://prove2.me/submissions/d8af0435-f6eb-4d8e-9e92-f0cd05e258c1

import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
set_option autoImplicit false
open QAlgorithms
open scoped MatrixOrder ComplexOrder
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (x : EuclideanSpace ℂ ι) : ‖act U x‖ = ‖x‖ := by
  have huu : U.conjTranspose * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (Unitary.star_mem hU)
  have hi : inner ℂ (act U x) (act U x) = inner ℂ x x := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, act, WithLp.ofLp_toLp]
    rw [Matrix.star_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, huu,
      Matrix.vecMul_one]
    exact dotProduct_comm _ _
  have hn : ‖act U x‖^2 = ‖x‖^2 := by
    calc
      _ = (inner ℂ (act U x) (act U x)).re := norm_sq_eq_re_inner (𝕜 := ℂ) _
      _ = (inner ℂ x x).re := congrArg Complex.re hi
      _ = _ := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  nlinarith [norm_nonneg (act U x), norm_nonneg x]
