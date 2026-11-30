-- Prove2me | solution 1 for GM.norton_rule_conway_norton_reduction
-- status  : ACCEPTED   (prove)
-- author  : @세리나
-- created : 2026-11-30T09:46:54.440718+00:00
-- url     : https://prove2.me/submissions/88956c10-a0a0-4274-a0af-7a604d38e6ed

import Mathlib
import Definitions.hex_ec.hex_a5.Def_GM

theorem solution (G : Type) [Group G] (r : GM.NortonRule G) :
    Nonempty (GM.McKayThompsonAssignment G) := by
  refine ⟨{ T := fun g n => (r.Vdim g n : ℚ), hconj := ?_ }⟩
  intro g k n
  exact congrArg (fun m : ℤ => (m : ℚ)) (r.hVconj g k n)
