-- Prove2me | solution 1 for MarkovScattering.BeamNormalAsymmetry.aa_pi_sub
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T06:27:20.572643+00:00
-- url     : https://prove2.me/submissions/7559c861-af94-4755-abe6-42f3260d407c

import Definitions.hex_b1.hex_1d.Def_MarkovScattering_BeamNormal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace MarkovScattering.BeamNormalAsymmetry
open Real Filter Topology
/-- Reflection `θ ↦ π - θ` exchanges `a` and `d`. -/
lemma _root_.solution (θ : ℝ) : aa (π - θ) = dd θ := by
  unfold aa dd; rw [Real.cos_pi_sub]; ring
