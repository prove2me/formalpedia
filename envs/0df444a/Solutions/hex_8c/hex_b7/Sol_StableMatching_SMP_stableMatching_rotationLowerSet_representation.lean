-- Prove2me | solution 1 for StableMatching.SMP.stableMatching_rotationLowerSet_representation
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:57:14.020215+00:00
-- url     : https://prove2.me/submissions/e9de6015-b669-43fc-9229-700e1cc2ffdf

import Mathlib
import Definitions.hex_75.hex_2a.Def_StableMatching_Rotation_Birkhoff

open StableMatching

theorem solution {n : ℕ}
    (smp : StableMatching.SMP n) :
    ∃ e : smp.StableMatching ≃o LowerSet smp.Rotation,
      (∀ M, e M = M.toRotationLowerSet) ∧
      (∀ D, e.symm D = StableMatching.SMP.StableMatching.ofRotationLowerSet D) := by
  exact ⟨StableMatching.SMP.Rotation.stableMatchingOrderIsoLowerSet, fun _ => rfl, fun _ => rfl⟩
