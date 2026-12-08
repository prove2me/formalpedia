-- Prove2me | solution 1 for UnambiguousHierCore.threshold_queries_determine_value
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T08:05:17.009703+00:00
-- url     : https://prove2.me/submissions/705efccf-2ff1-4053-a669-9224f8abd418

import Definitions.hex_4a.hex_c4.Def_UnambiguousHierCore_9YZVAR

open UnambiguousHierCore

theorem solution (u v : Nat)
    (hq : ∀ t : Nat, (t ≤ u ↔ t ≤ v)) : u = v := by
  have h1 : u ≤ v := (hq u).mp (Nat.le_refl u)
  have h2 : v ≤ u := (hq v).mpr (Nat.le_refl v)
  omega
