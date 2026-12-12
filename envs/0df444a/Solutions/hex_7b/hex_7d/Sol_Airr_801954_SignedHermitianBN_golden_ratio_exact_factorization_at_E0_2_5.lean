-- Prove2me | solution 1 for Airr_801954.SignedHermitianBN.golden_ratio_exact_factorization_at_E0_2_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:09:39.399993+00:00
-- url     : https://prove2.me/submissions/bd907029-fd21-4bd2-be13-86f7379a5851

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

theorem solution (Phi : Int) :
    10 * Phi * (5 * Phi - 2) ^ 2 - 2 =
      2 * (5 * Phi - 1) * (25 * Phi ^ 2 - 15 * Phi + 1) := by
  ring
