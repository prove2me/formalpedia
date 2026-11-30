-- Prove2me | solution 1 for BN.IsCompletelyPositive.submatrix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:29:01.342522+00:00
-- url     : https://prove2.me/submissions/a73c6eb8-5740-4a59-aec3-e29e8a1ce43a

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Theorems.hex_59.hex_c3.Thm_BN_isCompletelyPositive_iff_exists_mul_transpose

set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
omit [Fintype n] [DecidableEq n]
namespace BN
namespace IsCompletelyPositive
theorem _root_.solution {ι : Type*} [Fintype ι] {C : Matrix n n ℝ}
    (hC : IsCompletelyPositive C) (e : ι → n) :
    IsCompletelyPositive (C.submatrix e e) := by
  obtain ⟨r, A, hA, rfl⟩ := isCompletelyPositive_iff_exists_mul_transpose.1 hC
  refine isCompletelyPositive_iff_exists_mul_transpose.2
    ⟨r, A.submatrix e id, fun i j ↦ hA (e i) j, ?_⟩
  ext i j
  simp [mul_apply, submatrix_apply, transpose_apply]
end IsCompletelyPositive
end BN
