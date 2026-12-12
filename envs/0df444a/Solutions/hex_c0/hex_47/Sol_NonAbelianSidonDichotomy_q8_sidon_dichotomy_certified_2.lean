-- Prove2me | solution 2 for NonAbelianSidonDichotomy.q8_sidon_dichotomy_certified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T22:02:41.802932+00:00
-- url     : https://prove2.me/submissions/cad17b65-2210-4ab1-8f83-f68aaaacf0a8

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem solution :
    IsLSidon q8Ops (fun a : Fin 8 => a.val = 0 ∨ a.val = 2 ∨ a.val = 4) ∧
    (∀ x : Fin 8, q8Ops.mul x x = ⟨0, by decide⟩ ∨ q8Ops.mul x x = ⟨1, by decide⟩) ∧
    (∀ x y : Fin 8, q8Ops.mul x y ≠ q8Ops.mul y x → q8Ops.mul x x = q8Ops.mul y y) := by
  dsimp [IsLSidon, q8Ops]
  decide
