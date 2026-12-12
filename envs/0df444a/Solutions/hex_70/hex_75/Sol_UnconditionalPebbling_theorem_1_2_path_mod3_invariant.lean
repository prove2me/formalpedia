-- Prove2me | solution 1 for UnconditionalPebbling.theorem_1_2_path_mod3_invariant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:03:25.817426+00:00
-- url     : https://prove2.me/submissions/a8ee8112-2526-4257-bfa3-5f5714ff52a4

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV
import Theorems.hex_8f.hex_6a.Thm_UnconditionalPebbling_theorem_1_2_path_mod3_step

open UnconditionalPebbling

theorem solution {k : Nat} {c c' : Config}
    (hr : PebReach (pathGraph k) c c') :
    bipMod3 k c' % 3 = bipMod3 k c % 3 := by
  induction hr with
  | refl _ => rfl
  | step hs _ ih => rw [ih, theorem_1_2_path_mod3_step hs]
