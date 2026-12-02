-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.integral_sineLogTerm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:18:21.608123+00:00
-- url     : https://prove2.me/submissions/8e620dd7-1957-4685-8d76-6609c96b816d

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
import Theorems.hex_d6.hex_0f.Thm_SquareMaximality_ClosedWalk_boundary_evenClosedWordTerm_eq
import Theorems.hex_ae.hex_b7.Thm_SquareMaximality_ClosedWalk_integral_sin_pow_even_half

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
open Set MeasureTheory Filter
open scoped Interval Topology
namespace SquareMaximality.ClosedWalk
theorem _root_.solution (n : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi / 2, sineLogTerm n θ) =
      Real.pi * Boundary.evenClosedWordTerm n := by
  rw [show sineLogTerm n = fun θ : ℝ =>
      centralLogTerm n * Real.sin θ ^ (2 * (n + 1)) by rfl,
    intervalIntegral.integral_const_mul, integral_sin_pow_even_half,
    boundary_evenClosedWordTerm_eq]
  unfold centralLogTerm
  field_simp
end SquareMaximality.ClosedWalk
