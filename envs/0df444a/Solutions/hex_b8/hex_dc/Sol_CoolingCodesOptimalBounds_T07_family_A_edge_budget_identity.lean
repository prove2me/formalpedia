-- Prove2me | solution 1 for CoolingCodesOptimalBounds.T07_family_A_edge_budget_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:43:09.780351+00:00
-- url     : https://prove2.me/submissions/fdc4cdcc-a359-446a-b3e3-401b4a02dc6d

import Mathlib.Tactic.Ring
import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem solution (w ell : Nat) (hw : 4 ≤ w) :
    ell * ((2 * w - 4) * (2 * w - 5)) = 2 * ((2 * w - 3) * (ell * (w - 3)) + ell) := by
  obtain ⟨m, rfl⟩ : ∃ m, w = m + 4 := ⟨w - 4, by omega⟩
  have h1 : 2 * (m + 4) - 4 = 2 * m + 4 := by omega
  have h2 : 2 * (m + 4) - 5 = 2 * m + 3 := by omega
  have h3 : 2 * (m + 4) - 3 = 2 * m + 5 := by omega
  have h4 : m + 4 - 3 = m + 1 := by omega
  rw [h1, h2, h3, h4]; ring
