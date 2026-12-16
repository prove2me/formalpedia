-- Prove2me | solution 2 for Lu2026OA.lem_necessary_card
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T00:58:24.507631+00:00
-- url     : https://prove2.me/submissions/4177dc41-bb3f-4485-8731-ac994c824478

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib
open Lu2026OA

theorem solution {G : Type} [AddCommGroup G] [Fintype G] (hG : 2 ≤ Fintype.card G)
    (D : Fin 4 → G → G) (hD : IsDiffMatrix 4 D) : 4 ≤ Fintype.card G := by
  classical
  obtain ⟨j0, j1, hj⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card G)
  let E : Fin 4 → G := fun h => (D h j1 - D 0 j1) - (D h j0 - D 0 j0)
  have hinj : Function.Injective E := by
    intro h l hE
    by_contra hhl
    have key : D h j1 - D l j1 = D h j0 - D l j0 := by
      calc D h j1 - D l j1 = ((D h j1 - D 0 j1) - (D h j0 - D 0 j0)) - ((D l j1 - D 0 j1) - (D l j0 - D 0 j0)) + (D h j0 - D l j0) := by abel
        _ = D h j0 - D l j0 := by
          have : (D h j1 - D 0 j1) - (D h j0 - D 0 j0) = (D l j1 - D 0 j1) - (D l j0 - D 0 j0) := hE
          rw [this, sub_self, zero_add]
    exact hj ((hD h l hhl).1 key).symm
  have := Fintype.card_le_of_injective E hinj
  simpa using this


