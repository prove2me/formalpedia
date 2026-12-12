-- Prove2me | solution 2 for NonAbelianSidonDichotomy.fin8_cases
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T22:00:49.205856+00:00
-- url     : https://prove2.me/submissions/d93e864e-37ad-4a48-b0e8-eea21b134e10

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem solution {P : Fin 8 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩)
    (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩)
    (h4 : P ⟨4, by decide⟩) (h5 : P ⟨5, by decide⟩)
    (h6 : P ⟨6, by decide⟩) (h7 : P ⟨7, by decide⟩) : ∀ q : Fin 8, P q
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4
  | ⟨5, _⟩ => h5
  | ⟨6, _⟩ => h6
  | ⟨7, _⟩ => h7
  | ⟨n + 8, h⟩ => absurd h (by omega)
