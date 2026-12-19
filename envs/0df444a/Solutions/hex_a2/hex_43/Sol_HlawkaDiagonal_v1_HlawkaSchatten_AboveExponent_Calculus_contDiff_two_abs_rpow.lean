-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.contDiff_two_abs_rpow
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T01:50:56.008831+00:00
-- url     : https://prove2.me/submissions/a11c642d-b307-49ab-8e3b-eefe0405831a

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_e7.hex_cb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_hasDerivAt_signedPowerSlope
import Theorems.hex_f1.hex_d5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_contDiff_signedPowerSlope
import Theorems.hex_9b.hex_d5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_deriv_abs_rpow

open Filter
open scoped Topology ContDiff
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus

theorem solution {p : ℝ} (hp : 2 < p) :
    ContDiff ℝ 2 (fun x : ℝ => |x| ^ p) := by
  change ContDiff ℝ ((1 : ℕ∞ω) + 1) (fun x : ℝ => |x| ^ p)
  apply contDiff_succ_iff_deriv.mpr
  refine ⟨fun x => (hasDerivAt_abs_rpow x (by linarith : 1 < p)).differentiableAt,
    by simp, ?_⟩
  rw [deriv_abs_rpow hp]
  exact contDiff_const.mul (contDiff_signedPowerSlope hp)
