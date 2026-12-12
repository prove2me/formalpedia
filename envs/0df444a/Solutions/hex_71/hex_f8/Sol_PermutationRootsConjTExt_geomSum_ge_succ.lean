-- Prove2me | solution 1 for PermutationRootsConjTExt.geomSum_ge_succ
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:12:42.778668+00:00
-- url     : https://prove2.me/submissions/7ccd28bc-174b-49c1-ade3-d817bbfe6d6c

import Definitions.hex_50.hex_1a.Def_PermutationRootsConjTExt_8S4RP1

open PermutationRootsConjTExt

theorem solution (p : Nat) (hp : p ≥ 1) : ∀ v : Nat, geomSum p v ≥ v + 1
  | 0 => by simp [geomSum]
  | v + 1 => by
      have ih := solution p hp v
      have hp1 : p ^ (v + 1) ≥ 1 := Nat.one_le_pow (v + 1) p (by omega)
      simp only [geomSum]
      omega
