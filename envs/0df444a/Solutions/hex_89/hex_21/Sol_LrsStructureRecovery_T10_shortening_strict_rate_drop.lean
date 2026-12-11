-- Prove2me | solution 1 for LrsStructureRecovery.T10_shortening_strict_rate_drop
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:25:16.782143+00:00
-- url     : https://prove2.me/submissions/b53578b8-a751-4ea8-8afd-403265abe2c6

import Mathlib.Tactic
import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N
open LrsStructureRecovery
theorem solution (n k s : Nat) (hs : 0 < s) (hsk : s < k) (hkn : k < n) :
    (k - s) * n < k * (n - s) := by
  obtain ⟨a, rfl⟩ : ∃ a, k = s + a := ⟨k - s, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n = s + a + b := ⟨n - (s + a), by omega⟩
  have e1 : s + a - s = a := by omega
  have e2 : s + a + b - s = a + b := by omega
  rw [e1, e2]
  have : 0 < a := by omega
  have : 0 < b := by omega
  nlinarith [Nat.mul_pos hs ‹0 < b›]
