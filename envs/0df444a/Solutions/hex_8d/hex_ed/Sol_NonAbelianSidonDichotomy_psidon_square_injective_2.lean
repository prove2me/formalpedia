-- Prove2me | solution 2 for NonAbelianSidonDichotomy.psidon_square_injective
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:48:42.658746+00:00
-- url     : https://prove2.me/submissions/069aa6f2-cb30-4ef9-8a1f-83460ddaf8c2

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy
theorem solution {G : Type} (Gops : GroupOps G) (A : G → Prop)
    (hP : IsPSidon Gops A) (a b : G) (ha : A a) (hb : A b)
    (hsq : Gops.mul a a = Gops.mul b b) : a = b := by
  rcases hP a a b b ha ha hb hb hsq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
