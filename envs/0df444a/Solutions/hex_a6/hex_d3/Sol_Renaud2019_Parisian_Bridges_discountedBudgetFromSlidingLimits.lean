-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.discountedBudgetFromSlidingLimits
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:11:38.48823+00:00
-- url     : https://prove2.me/submissions/88ed8aef-f06e-472a-93c7-76b6048715c7

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Linarith

open Filter Set
open scoped Topology
set_option autoImplicit false

theorem solution (A C E G K : ℕ → ℝ) (a c g k cash : ℝ)
    (hA : Tendsto A atTop (𝓝 a)) (hC : Tendsto C atTop (𝓝 c))
    (hG : Tendsto G atTop (𝓝 g)) (hK : Tendsto K atTop (𝓝 k))
    (hE : Tendsto E atTop (𝓝 0)) (hGK : g+k ≤ 0)
    (hCash : cash ≤ c)
    (hstep : ∀ᶠ n in atTop, C n - A n ≤ G n + K n + E n) :
    cash ≤ a := by
  have H := le_of_tendsto_of_tendsto (hC.sub hA) ((hG.add hK).add hE) hstep
  linarith
