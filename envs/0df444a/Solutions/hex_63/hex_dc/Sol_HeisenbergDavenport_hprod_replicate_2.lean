-- Prove2me | solution 2 for HeisenbergDavenport.hprod_replicate
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:08:31.305773+00:00
-- url     : https://prove2.me/submissions/ae977c9d-3aef-4212-977d-e6c41537c03f

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem solution (k : Nat) (g : HElem) (n : Nat) :
    hprod k (List.replicate n g) = hpow k g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, hprod, hpow, ih]
