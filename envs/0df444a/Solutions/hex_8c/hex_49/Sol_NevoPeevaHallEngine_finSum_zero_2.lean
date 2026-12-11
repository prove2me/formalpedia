-- Prove2me | solution 2 for NevoPeevaHallEngine.finSum_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:01:15.854758+00:00
-- url     : https://prove2.me/submissions/52dcd643-3179-4f06-8a94-90d43d3ae581

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem solution : ∀ (m : Nat), finSum m (fun _ => 0) = 0
  | 0 => rfl
  | m + 1 => by simp [finSum, solution m]
