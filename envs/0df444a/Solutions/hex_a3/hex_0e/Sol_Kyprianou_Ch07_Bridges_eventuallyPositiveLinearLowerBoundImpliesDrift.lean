-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.eventuallyPositiveLinearLowerBoundImpliesDrift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:27:33.903565+00:00
-- url     : https://prove2.me/submissions/b9664826-9d80-4098-979d-ff3258bc9453

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_a9.hex_ac.Def_Kyprianou_Ch07_DriftOscillationObservables
import Definitions.hex_ec.hex_58.Def_Kyprianou_Ch07_LevyMeanAndTailTests
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (f : NNReal → Real) (d : Real) (hd : 0 < d)
    (h : ∀ᶠ t in atTop, d ≤ f t / (t:Real)) :
    Tendsto f atTop atTop := by
  apply tendsto_atTop.2
  intro B
  let r := max 1 (B/d)
  have hr : 0 ≤ r := (by norm_num : (0:Real)≤1).trans (le_max_left _ _)
  filter_upwards [h,eventually_ge_atTop r.toNNReal] with t ht htr
  have ht' : r ≤ (t:Real) := by
    have he : (r.toNNReal:Real) ≤ (t:Real) := by exact_mod_cast htr
    rwa [Real.coe_toNNReal r hr] at he
  have htpos : 0<(t:Real) := (by norm_num : (0:Real)<1).trans_le ((le_max_left _ _).trans ht')
  have h1 := (le_div_iff₀ htpos).1 ht
  have h2 := (div_le_iff₀ hd).1 ((le_max_right 1 (B/d)).trans ht')
  exact h2.trans (by simpa [mul_comm] using h1)
