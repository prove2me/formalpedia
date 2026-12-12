-- Prove2me | solution 1 for Airr_801954.SignedHermitianBN.ud_edge_slack_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:09:17.567825+00:00
-- url     : https://prove2.me/submissions/626dfc4b-dece-41ea-b1dc-198fcfa78f3b

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

theorem solution (s : Int) :
    2 * (1 - s) = (1 - s) ^ 2 + (1 - s ^ 2) := by
  ring
