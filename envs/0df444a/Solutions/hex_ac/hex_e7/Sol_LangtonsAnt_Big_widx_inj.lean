-- Prove2me | solution 1 for LangtonsAnt.Big.widx_inj
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:31.68161+00:00
-- url     : https://prove2.me/submissions/083dc290-0fc0-4ac4-9dc6-1092b9f8ee24

import Definitions.hex_ff.hex_53.Def_LangtonsAnt_FastBig

open LangtonsAnt in
theorem solution {o z p : Cell} {i j : Nat} (hz : Big.widx o z = some j) (hp : Big.widx o p = some i) :
    i = j ↔ z = p := by
  unfold Big.widx at hz hp
  by_cases h1 : o.x ≤ z.x ∧ z.x < o.x + 1024 ∧ o.y ≤ z.y ∧ z.y < o.y + 1024
  · by_cases h2 : o.x ≤ p.x ∧ p.x < o.x + 1024 ∧ o.y ≤ p.y ∧ p.y < o.y + 1024
    · rw [if_pos h1] at hz
      rw [if_pos h2] at hp
      have e1 := Option.some.inj hz
      have e2 := Option.some.inj hp
      constructor
      · intro e
        apply Cell.ext <;> omega
      · intro e
        subst e
        omega
    · rw [if_neg h2] at hp
      cases hp
  · rw [if_neg h1] at hz
    cases hz
