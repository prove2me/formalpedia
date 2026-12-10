-- Prove2me | solution 2 for ObliviousUnambiguousHierarchy.nodup_map_cons
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:42:26.66608+00:00
-- url     : https://prove2.me/submissions/8bd064bc-4dce-4d28-b220-be20e6df7f3e

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy

theorem solution (b : Bool) : ∀ {L : List BitStr}, L.Nodup → (L.map (fun s => b :: s)).Nodup
  | [], _ => List.nodup_nil
  | a :: tl, h => by
      rcases List.nodup_cons.mp h with ⟨ha, htl⟩
      refine List.nodup_cons.mpr ⟨?_, solution b htl⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨x, hxtl, hxeq⟩
      have : x = a := (List.cons.inj hxeq).2
      exact ha (this ▸ hxtl)
