-- Prove2me | solution 1 for StableMatchingBounds.pointedSimpleBoth_bijection_classC
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:57:58.827453+00:00
-- url     : https://prove2.me/submissions/48ee5487-7b15-41c0-9f46-5d277fd1b515

import Mathlib
import Definitions.hex_17.hex_52.Def_StableMatchingBounds_BasicSavings_PointedMatching

open StableMatching StableMatchingBounds

theorem solution {n : ℕ}
    (smp : SMP n) (dir : OutwardDirection) :
    ∃ e : {p : PointedMatching smp // p.IsSimpleBoth} ≃
        {p : PointedMatching smp // p.2 ∈ classC p.1 dir},
      ∀ p, (e p).val.2 = p.val.2 := by
  exact ⟨pointedSimpleBothEquivC smp dir, fun _ => rfl⟩
