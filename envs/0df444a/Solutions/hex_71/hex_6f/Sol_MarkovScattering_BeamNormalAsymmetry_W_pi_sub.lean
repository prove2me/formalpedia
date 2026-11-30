-- Prove2me | solution 1 for MarkovScattering.BeamNormalAsymmetry.W_pi_sub
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T06:27:57.673417+00:00
-- url     : https://prove2.me/submissions/9cd8bd6a-f296-468b-b2d7-e5a6edcb7408

import Definitions.hex_b1.hex_1d.Def_MarkovScattering_BeamNormal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace MarkovScattering.BeamNormalAsymmetry
open Real Filter Topology
lemma _root_.solution (κ θ : ℝ) : W κ (π - θ) = W κ θ := by
  unfold W retOdds; rw [Real.sin_pi_sub]
