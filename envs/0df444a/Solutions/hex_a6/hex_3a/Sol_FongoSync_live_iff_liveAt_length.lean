-- Prove2me | solution 1 for FongoSync.live_iff_liveAt_length
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T08:06:50.340803+00:00
-- url     : https://prove2.me/submissions/eba5da84-21d2-48d9-9f0c-00a4de236454

import Definitions.hex_73.hex_4f.Def_FongoSync_View
import Definitions.hex_f2.hex_2c.Def_FongoSync_Run
import Theorems.hex_0c.hex_7d.Thm_FongoSync_liveAt_mono
import Theorems.hex_fe.hex_16.Thm_FongoSync_liveAt_stable
import Theorems.hex_14.hex_4c.Thm_FongoSync_exists_stable

set_option autoImplicit false
open FongoSync
open Classical
variable (sc : Schema) (inp : Inputs)
namespace FongoSync
theorem _root_.solution (g : Gid) : Live sc inp g ↔ liveAt sc inp inp.gids.length g := by
  obtain ⟨k, hk, hs⟩ := exists_stable sc inp
  have stable : ∀ j, liveAt sc inp j g → liveAt sc inp k g := by
    intro j hj
    rcases Nat.le_total j k with hjk | hkj
    · exact liveAt_mono sc inp hjk hj
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
      exact (liveAt_stable sc inp hs d g).mp hj
  constructor
  · rintro ⟨j, hj⟩; exact liveAt_mono sc inp hk (stable j hj)
  · intro h; exact ⟨_, h⟩
end FongoSync
