-- Prove2me | solution 1 for SinkhornTropicalCore.getLast_cons_append_singleton
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:08:13.091722+00:00
-- url     : https://prove2.me/submissions/6da117ac-c43d-44b9-aa52-8612c978c55b

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem solution {α : Type} :
    ∀ (mid : List α) (u v : α), (u :: (mid ++ [v])).getLast (by simp) = v
  | [], _, _ => rfl
  | x :: xs, _, v => solution xs x v
