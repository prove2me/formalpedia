-- Prove2me | solution 1 for NonAbelianSidonDichotomy.dic_psidon_at_most_one_noncyclic
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:01:13.816282+00:00
-- url     : https://prove2.me/submissions/678f99d1-b852-4436-b747-6678b1acf167

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem solution {H : Type} (Hops : AbGroupOps H) (z : H)
    (hz2 : Hops.mul z z = Hops.one) (A : H × Bool → Prop)
    (hP : IsPSidon (dicGenOps Hops z hz2) A) (v1 v2 : H)
    (ha : A (v1, true)) (hb : A (v2, true)) : v1 = v2 := by
  have e : ∀ v : H, (dicGenOps Hops z hz2).mul (v, true) (v, true) = (Hops.mul Hops.one z, false) := by
    intro v
    show (Hops.mul (Hops.mul v (Hops.inv v)) z, false) = _
    rw [Hops.mul_inv]
  have := hP (v1, true) (v1, true) (v2, true) (v2, true) ha ha hb hb ((e v1).trans (e v2).symm)
  rcases this with ⟨h, _⟩ | ⟨h, _⟩ <;> exact congrArg Prod.fst h
