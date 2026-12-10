-- Prove2me | solution 1 for MIPRE.IsRE.padRight
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T15:56:19.864249+00:00
-- url     : https://prove2.me/submissions/a9438505-3cd0-4e8d-893b-9b70e8228e0b

import Mathlib
import Definitions.hex_8d.hex_7c.Def_MIPRE_Foundations_ClassMIPStarComputable

open MIPRE MIPRE.Cost
theorem solution {L : Set BitStr} (hL : IsRE L) (s : BitStr) : IsRE {z | z ++ s ∈ L} := by
  unfold IsRE at *
  have hc : Computable (fun z : BitStr => z ++ s) :=
    (Primrec.list_append.comp Primrec.id (Primrec.const s)).to_comp
  exact hL.comp hc
