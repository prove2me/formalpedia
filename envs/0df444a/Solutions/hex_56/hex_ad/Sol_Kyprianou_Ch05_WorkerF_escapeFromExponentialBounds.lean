-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.escapeFromExponentialBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:06:06.140172+00:00
-- url     : https://prove2.me/submissions/b542f93e-730b-4e76-9c3e-17bac6939f83

import Mathlib
open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false


/-- Squeeze the complement tail and atom by a vanishing transform. -/
theorem solution
    (L tail atom : ℝ → ℝ) (c : ℝ)
    (hL : Tendsto L atTop (nhds 0))
    (hTail : ∀ᶠ x in atTop, 0 ≤ 1-tail x ∧ 1-tail x ≤ c * L x)
    (hAtom : ∀ᶠ x in atTop, 0 ≤ atom x ∧ atom x ≤ L x) :
    Tendsto tail atTop (nhds 1) ∧ Tendsto atom atTop (nhds 0) := by
  have hc0 : Tendsto (fun _ : ℝ => c) atTop (nhds c) := tendsto_const_nhds
  have hc : Tendsto (fun x => c * L x) atTop (nhds 0) := by
    simpa using hc0.mul hL
  have hz : Tendsto (fun x => 1-tail x) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hc (hTail.mono fun _ h => h.1)
      (hTail.mono fun _ h => h.2)
  constructor
  · have hOne : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
    have ht := hOne.sub hz
    simpa using ht
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hL (hAtom.mono fun _ h => h.1)
      (hAtom.mono fun _ h => h.2)

