-- Prove2me | solution 1 for ObliviousUnambiguousHierarchy.nodup_map_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T17:35:42.761923+00:00
-- url     : https://prove2.me/submissions/584511a6-9c17-48c4-9f06-500f87aff52c

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy
theorem solution (b : Bool) : ∀ {L : List BitStr}, L.Nodup → (L.map (fun s => b :: s)).Nodup := by
  intro L h
  exact List.Pairwise.map _ (fun x y hxy h2 => hxy (List.cons.inj h2).2) h
