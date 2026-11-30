-- Prove2me | solution 1 for MarkovScattering.BeamNormalAsymmetry.dd_pi_sub
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T06:27:44.489509+00:00
-- url     : https://prove2.me/submissions/5a1b6275-ad80-40d1-a89c-baa5da50fbd8

import Definitions.hex_b1.hex_1d.Def_MarkovScattering_BeamNormal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace MarkovScattering.BeamNormalAsymmetry
open Real Filter Topology
lemma _root_.solution (θ : ℝ) : dd (π - θ) = aa θ := by
  unfold aa dd; rw [Real.cos_pi_sub]; ring
