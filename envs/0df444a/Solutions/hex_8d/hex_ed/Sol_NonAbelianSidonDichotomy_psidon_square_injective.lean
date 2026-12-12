-- Prove2me | solution 1 for NonAbelianSidonDichotomy.psidon_square_injective
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:46:56.15328+00:00
-- url     : https://prove2.me/submissions/4762e27d-805c-4bd1-a32f-d47fa2b18272

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem solution {G : Type} (Gops : GroupOps G) (A : G → Prop)
    (hP : IsPSidon Gops A) (a b : G) (ha : A a) (hb : A b)
    (hsq : Gops.mul a a = Gops.mul b b) : a = b := by
  rcases hP a a b b ha ha hb hb hsq with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact h1
  · exact h1
