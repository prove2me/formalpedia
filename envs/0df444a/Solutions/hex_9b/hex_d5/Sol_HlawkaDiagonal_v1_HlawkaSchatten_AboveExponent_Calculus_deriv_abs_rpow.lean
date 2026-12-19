-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.deriv_abs_rpow
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T01:50:11.521113+00:00
-- url     : https://prove2.me/submissions/112fb802-d6a9-428b-af0a-4bb494293d8e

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

open Filter
open scoped Topology ContDiff
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus

theorem solution {p : ℝ} (hp : 2 < p) :
    deriv (fun x : ℝ => |x| ^ p) = fun x => p * (|x| ^ (p - 2) * x) := by
  funext x
  simpa only [mul_assoc] using (hasDerivAt_abs_rpow x (by linarith : 1 < p)).deriv
