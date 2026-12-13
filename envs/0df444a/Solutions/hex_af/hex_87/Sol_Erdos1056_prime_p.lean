-- Prove2me | solution 1 for Erdos1056.prime_p
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:59.545906+00:00
-- url     : https://prove2.me/submissions/1ccce538-4555-42fe-9101-36a564c371e4

import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum.Prime
import Definitions.hex_5f.hex_9a.Def_Erdos1056

theorem solution : Nat.Prime 34614961 := by
  norm_num
