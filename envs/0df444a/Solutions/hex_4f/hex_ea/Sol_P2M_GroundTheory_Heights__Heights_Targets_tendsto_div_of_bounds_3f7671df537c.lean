-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_tendsto_div_of_bounds_3f7671df537c
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:41:00.083245+00:00
-- url     : https://prove2.me/submissions/0da57ea8-0c1a-4d4e-a9a4-9ef5b03cf742

import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Filter Topology

theorem solution {h c : ℕ → ℝ} {T : ℝ}
    (hc : ∀ᶠ n in atTop, 0 < c n)
    (hlo : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (T - ε) * c n ≤ h n)
    (hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, h n ≤ (T + ε) * c n) :
    Tendsto (fun n => h n / c n) atTop (𝓝 T) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    have he : 0 < (T - a) / 2 := by linarith
    filter_upwards [hc, hlo ((T - a) / 2) he] with n hn hlow
    have hdiv : T - (T - a) / 2 ≤ h n / c n := (le_div_iff₀ hn).2 hlow
    linarith
  · intro b hb
    have he : 0 < (b - T) / 2 := by linarith
    filter_upwards [hc, hup ((b - T) / 2) he] with n hn hupp
    have hdiv : h n / c n ≤ T + (b - T) / 2 := (div_le_iff₀ hn).2 hupp
    linarith
