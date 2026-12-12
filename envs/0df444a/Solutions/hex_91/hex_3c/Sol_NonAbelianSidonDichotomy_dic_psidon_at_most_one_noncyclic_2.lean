-- Prove2me | solution 2 for NonAbelianSidonDichotomy.dic_psidon_at_most_one_noncyclic
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T22:00:04.118757+00:00
-- url     : https://prove2.me/submissions/56258098-a7ce-4bd4-8302-6828de1626ad

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3
import Theorems.hex_8d.hex_ed.Thm_NonAbelianSidonDichotomy_psidon_square_injective

open NonAbelianSidonDichotomy

theorem solution {H : Type} (Hops : AbGroupOps H) (z : H)
    (hz2 : Hops.mul z z = Hops.one) (A : H × Bool → Prop)
    (hP : IsPSidon (dicGenOps Hops z hz2) A) (v1 v2 : H)
    (ha : A (v1, true)) (hb : A (v2, true)) : v1 = v2 := by
  have hsq : (dicGenOps Hops z hz2).mul (v1, true) (v1, true) =
             (dicGenOps Hops z hz2).mul (v2, true) (v2, true) := by
    simp only [dicGenOps, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Hops.mul_inv, Hops.one_mul]
  exact congrArg Prod.fst (psidon_square_injective (dicGenOps Hops z hz2) A hP (v1, true) (v2, true) ha hb hsq)
