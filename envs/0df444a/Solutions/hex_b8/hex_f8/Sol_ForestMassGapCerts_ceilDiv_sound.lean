-- Prove2me | solution 1 for ForestMassGapCerts.ceilDiv_sound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:52:26.903596+00:00
-- url     : https://prove2.me/submissions/3b820f4e-c4da-4d38-a203-a1ba9fae0578

import Definitions.hex_5d.hex_eb.Def_ForestMassGapCerts_9NGAYK

open ForestMassGapCerts

theorem solution (a d : Nat) (hd : d > 0) : a <= d * ceilDiv a d := by
  unfold ceilDiv
  have h1 : (a + d - 1) = d * ((a + d - 1) / d) + (a + d - 1) % d := (Nat.div_add_mod (a + d - 1) d).symm
  have h2 : (a + d - 1) % d < d := Nat.mod_lt (a + d - 1) hd
  omega
