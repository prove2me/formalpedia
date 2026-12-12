-- Prove2me | solution 1 for UnconditionalPebbling.total_of_stackedAt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:59:36.624482+00:00
-- url     : https://prove2.me/submissions/70039acd-f9f0-4bf3-88fe-fdd29be94b76

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV
import Theorems.hex_f3.hex_48.Thm_UnconditionalPebbling_natSum_congr
import Theorems.hex_80.hex_85.Thm_UnconditionalPebbling_natSum_single

open UnconditionalPebbling

theorem solution {n z : Nat} {c : Config} (hs : IsStackedAt n c z) :
    total n c = c z := by
  unfold total
  rw [natSum_congr (g := fun i => if i = z then c z else 0) (fun i hi => by
    by_cases hiz : i = z
    · subst hiz; simp
    · simp [hiz, hs.2.2 i hi hiz])]
  exact natSum_single n z (c z) hs.1
