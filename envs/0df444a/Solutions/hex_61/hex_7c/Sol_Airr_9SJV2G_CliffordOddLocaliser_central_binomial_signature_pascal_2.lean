-- Prove2me | solution 2 for Airr_9SJV2G.CliffordOddLocaliser.central_binomial_signature_pascal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:41:23.350712+00:00
-- url     : https://prove2.me/submissions/46204611-9fbf-4e5e-950d-66b5743176b4

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem solution (r : Nat) (hr : r ≥ 1) :
    sumBinom (2 * r) r = sumBinom (2 * r) (r - 1) + binom (2 * r) r := by
  cases r with
  | zero => omega
  | succ m =>
    simp [sumBinom]
