-- Prove2me | solution 1 for GlobalTheory.MBLow.JetBCGen.isLocalRing_dual
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:10:34.907454+00:00
-- url     : https://prove2.me/submissions/d46f2a63-9ef1-4e49-9be8-535eac8909e7

import Mathlib
open TrivSqZeroExt
theorem solution (k : Type) [Field k] : IsLocalRing (DualNumber k) := by
  infer_instance
