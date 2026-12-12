-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.strongInd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:53:33.860879+00:00
-- url     : https://prove2.me/submissions/20fa8b6e-1b97-4478-affd-3119b1ae6701

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution {P : Nat → Prop} (step : ∀ n, (∀ m, m < n → P m) → P n) (n : Nat) : P n :=
  Nat.strongRecOn n step
