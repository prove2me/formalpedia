-- Prove2me | solution 1 for HeisenbergDavenport.hprod_replicate
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T15:02:35.164209+00:00
-- url     : https://prove2.me/submissions/fc54c37d-74eb-4c49-8caf-b080895cc387

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport
theorem solution (k : Nat) (g : HElem) (n : Nat) :
    hprod k (List.replicate n g) = hpow k g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate, hprod, hpow, ih]
