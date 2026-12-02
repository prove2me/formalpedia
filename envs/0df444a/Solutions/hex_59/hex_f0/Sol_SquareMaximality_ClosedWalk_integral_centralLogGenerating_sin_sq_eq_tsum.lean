-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.integral_centralLogGenerating_sin_sq_eq_tsum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:21:31.717159+00:00
-- url     : https://prove2.me/submissions/3aa31afc-15f4-4b30-84b0-151cb57bb993

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
import Theorems.hex_be.hex_03.Thm_SquareMaximality_ClosedWalk_integral_sineLogTerm
import Theorems.hex_39.hex_98.Thm_SquareMaximality_ClosedWalk_sineLogTerm_integrable_restrict
import Theorems.hex_c2.hex_7c.Thm_SquareMaximality_ClosedWalk_summable_integral_norm_sineLogTerm
import Theorems.hex_d7.hex_10.Thm_SquareMaximality_ClosedWalk_sineLogTerm_tsum_eq_centralLogGenerating

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
open Set MeasureTheory Filter
open scoped Interval Topology
namespace SquareMaximality.ClosedWalk
theorem _root_.solution :
    (∫ θ in (0 : ℝ)..Real.pi / 2,
        centralLogGenerating (Real.sin θ ^ 2)) =
      Real.pi * (∑' n : ℕ, Boundary.evenClosedWordTerm n) := by
  have hsum := MeasureTheory.hasSum_integral_of_summable_integral_norm
    sineLogTerm_integrable_restrict summable_integral_norm_sineLogTerm
  calc
    (∫ θ in (0 : ℝ)..Real.pi / 2,
        centralLogGenerating (Real.sin θ ^ 2)) =
        ∫ θ, (∑' n : ℕ, sineLogTerm n θ)
          ∂(volume.restrict (Set.Ioc (0 : ℝ) (Real.pi / 2))) := by
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
      apply integral_congr_ae
      filter_upwards with θ
      exact (sineLogTerm_tsum_eq_centralLogGenerating θ).symm
    _ = ∑' n : ℕ, ∫ θ, sineLogTerm n θ
          ∂(volume.restrict (Set.Ioc (0 : ℝ) (Real.pi / 2))) :=
      hsum.tsum_eq.symm
    _ = ∑' n : ℕ, Real.pi * Boundary.evenClosedWordTerm n := by
      apply tsum_congr
      intro n
      rw [← intervalIntegral.integral_of_le
        (by positivity : (0 : ℝ) ≤ Real.pi / 2), integral_sineLogTerm]
    _ = Real.pi * (∑' n : ℕ, Boundary.evenClosedWordTerm n) := by
      rw [tsum_mul_left]
end SquareMaximality.ClosedWalk
