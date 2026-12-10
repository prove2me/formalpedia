-- Prove2me | solution 1 for MIPRE.REPred.union
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T14:54:38.207748+00:00
-- url     : https://prove2.me/submissions/10887120-e2d7-49ec-8c52-1989d0c66937

import Mathlib
import Definitions.hex_8d.hex_7c.Def_MIPRE_Foundations_ClassMIPStarComputable

open MIPRE MIPRE.Cost
theorem solution {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred fun a => p a ∨ q a := by
  obtain ⟨k, hk, hkm⟩ := Partrec.merge' hp hq
  refine hk.of_eq fun a => ?_
  refine Part.ext' ?_ (fun _ _ => rfl)
  rw [(hkm a).2]
  simp [Part.assert]
