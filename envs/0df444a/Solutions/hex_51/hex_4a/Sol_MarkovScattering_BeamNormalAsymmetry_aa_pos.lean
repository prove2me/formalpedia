-- Prove2me | solution 1 for MarkovScattering.BeamNormalAsymmetry.aa_pos
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T06:27:07.729669+00:00
-- url     : https://prove2.me/submissions/6260298b-1f42-4ba0-88a9-cf7e438da899

import Definitions.hex_b1.hex_1d.Def_MarkovScattering_BeamNormal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace MarkovScattering.BeamNormalAsymmetry
open Real Filter Topology
lemma _root_.solution {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) : 0 < aa θ := by
  have : Real.cos θ < 1 := by
    have := Real.sin_pos_of_pos_of_lt_pi h0 hπ
    nlinarith [Real.sin_sq_add_cos_sq θ, Real.cos_le_one θ]
  unfold aa; linarith
