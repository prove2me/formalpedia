-- Prove2me | solution 1 for BN.IsCompletelyPositive.nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:04:18.486466+00:00
-- url     : https://prove2.me/submissions/fe0fdbd4-6c53-44ad-b23b-184bd57fbeac

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic

set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
omit [Fintype n] [DecidableEq n]
namespace BN
namespace IsCompletelyPositive
theorem _root_.solution {C : Matrix n n ℝ} (hC : IsCompletelyPositive C)
    (i j : n) : 0 ≤ C i j := by
  obtain ⟨_, p, hp, rfl⟩ := hC
  simp only [Matrix.sum_apply, vecMulVec_apply]
  exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hp a i) (hp a j)
end IsCompletelyPositive
end BN
