-- Prove2me | solution 1 for FermionicKyFanMultigraph.lam_S_exceeds_core_Q
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:43:11.57319+00:00
-- url     : https://prove2.me/submissions/78601e1e-1f7a-4d72-a723-5d25b1191aff

import Mathlib.Tactic

theorem solution (r a : Int) :
    let z := r * (r * a + r - 1)
    z * z - r * (r * a - 1) * z - 2 * a * r * r * r * r
    = - r * r * r * ((a - 1) * r + 1) := by
  intro z
  simp only [z]
  ring
