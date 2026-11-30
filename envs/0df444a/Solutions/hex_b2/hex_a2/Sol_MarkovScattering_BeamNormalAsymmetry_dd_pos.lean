-- Prove2me | solution 1 for MarkovScattering.BeamNormalAsymmetry.dd_pos
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T06:27:09.145613+00:00
-- url     : https://prove2.me/submissions/a3d7572a-b204-499b-ba2d-9a5d878ede4d

import Definitions.hex_b1.hex_1d.Def_MarkovScattering_BeamNormal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace MarkovScattering.BeamNormalAsymmetry
open Real Filter Topology
lemma _root_.solution {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) : 0 < dd θ := by
  have : -1 < Real.cos θ := by
    have := Real.sin_pos_of_pos_of_lt_pi h0 hπ
    nlinarith [Real.sin_sq_add_cos_sq θ, Real.neg_one_le_cos θ]
  unfold dd; linarith
