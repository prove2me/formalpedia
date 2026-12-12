-- Prove2me | solution 1 for NonAbelianSidonDichotomy.fin8_cases
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:47:41.840294+00:00
-- url     : https://prove2.me/submissions/17304777-2036-4a21-a624-ab46b28573a2

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy
theorem solution {P : Fin 8 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩)
    (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩)
    (h4 : P ⟨4, by decide⟩) (h5 : P ⟨5, by decide⟩)
    (h6 : P ⟨6, by decide⟩) (h7 : P ⟨7, by decide⟩) : ∀ q : Fin 8, P q := by
  intro q
  obtain ⟨i, hi⟩ := q
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | 6, _ => exact h6
  | 7, _ => exact h7
