-- Prove2me | solution 2 for Renaud2019.Parisian.Bridges.discountedBudgetFromSlidingLimits
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:11:51.320333+00:00
-- url     : https://prove2.me/submissions/125005c2-3f06-4d24-985b-4b34db84ca51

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
  have h1 : Tendsto (fun n => C n - A n) atTop (𝓝 (c - a)) := hC.sub hA
  have h2 : Tendsto (fun n => G n + K n + E n) atTop (𝓝 (g + k + 0)) := (hG.add hK).add hE
  have := le_of_tendsto_of_tendsto h1 h2 hstep
  linarith
#print axioms solution
