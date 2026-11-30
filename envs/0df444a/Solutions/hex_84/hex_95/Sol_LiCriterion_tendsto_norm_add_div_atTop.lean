-- Prove2me | solution 1 for LiCriterion.tendsto_norm_add_div_atTop
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:04:08.258979+00:00
-- url     : https://prove2.me/submissions/110d8ee5-a78a-4641-8a4b-047da3f63d7c

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.NhdsWithin
import Definitions.hex_db.hex_9e.Def_Lc_LiCriterion_LogDerivPole
import Theorems.hex_60.hex_8c.Thm_LiCriterion_tendsto_atTop_sub_of_bounded
import Theorems.hex_71.hex_b1.Thm_LiCriterion_tendsto_norm_div_sub_atTop

set_option autoImplicit false
open scoped Topology
open Filter
open LiCriterion
namespace LiCriterion
theorem _root_.solution (n : ℂ) (hn : n ≠ 0) (z0 : ℂ) (g : ℂ → ℂ)
    (hg : ∃ M, ∀ᶠ z in 𝓝[≠] z0, ‖g z‖ ≤ M) :
    Tendsto (fun z => ‖n / (z - z0) + g z‖) (𝓝[≠] z0) atTop := by
  have hdiv : Tendsto (fun z => ‖n / (z - z0)‖) (𝓝[≠] z0) atTop :=
    tendsto_norm_div_sub_atTop n hn z0
  have hsub : Tendsto (fun z => ‖n / (z - z0)‖ - ‖g z‖) (𝓝[≠] z0) atTop :=
    tendsto_atTop_sub_of_bounded hdiv hg
  refine tendsto_atTop_mono ?_ hsub
  intro z
  have htri : ‖n / (z - z0)‖ ≤ ‖n / (z - z0) + g z‖ + ‖g z‖ := by
    have : n / (z - z0) = (n / (z - z0) + g z) - g z := by ring
    calc
      ‖n / (z - z0)‖ = ‖(n / (z - z0) + g z) - g z‖ :=
        congrArg (fun w : ℂ => ‖w‖) this
      _ ≤ ‖n / (z - z0) + g z‖ + ‖g z‖ := norm_sub_le _ _
  linarith
end LiCriterion
