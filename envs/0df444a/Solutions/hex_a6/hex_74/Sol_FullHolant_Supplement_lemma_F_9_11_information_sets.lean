-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_9_11_information_sets
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:17:09.768765+00:00
-- url     : https://prove2.me/submissions/85f05443-d7bb-4300-80fb-027bfeac1899

import Mathlib

set_option autoImplicit false

theorem solution :
    (∀ (a a' : Bool) (u u' : Fin 8),
      (∀ t : Fin 8, t ∈ ({0, 4, 2, 1} : Finset (Fin 8)) →
        (a ^^ ((u.val.testBit 0 && t.val.testBit 0) ^^ (u.val.testBit 1 && t.val.testBit 1) ^^
          (u.val.testBit 2 && t.val.testBit 2))) =
        (a' ^^ ((u'.val.testBit 0 && t.val.testBit 0) ^^ (u'.val.testBit 1 && t.val.testBit 1) ^^
          (u'.val.testBit 2 && t.val.testBit 2)))) →
      a = a' ∧ u = u') ∧
    (∀ (a a' : Bool) (u u' : Fin 8),
      (∀ t : Fin 8, t ∈ ({3, 5, 6, 7} : Finset (Fin 8)) →
        (a ^^ ((u.val.testBit 0 && t.val.testBit 0) ^^ (u.val.testBit 1 && t.val.testBit 1) ^^
          (u.val.testBit 2 && t.val.testBit 2))) =
        (a' ^^ ((u'.val.testBit 0 && t.val.testBit 0) ^^ (u'.val.testBit 1 && t.val.testBit 1) ^^
          (u'.val.testBit 2 && t.val.testBit 2)))) →
      a = a' ∧ u = u') ∧
    (∀ (a a' : Bool) (u u' : Fin 8),
      (∀ t : Fin 8, t ∈ ({0, 4, 2, 1} : Finset (Fin 8)) →
        (a ^^ ((u.val.testBit 0 && t.val.testBit 0) ^^ (u.val.testBit 1 && t.val.testBit 1) ^^
          (u.val.testBit 2 && t.val.testBit 2))) ≠
        (a' ^^ ((u'.val.testBit 0 && t.val.testBit 0) ^^ (u'.val.testBit 1 && t.val.testBit 1) ^^
          (u'.val.testBit 2 && t.val.testBit 2)))) →
      ∀ t : Fin 8,
        (a ^^ ((u.val.testBit 0 && t.val.testBit 0) ^^ (u.val.testBit 1 && t.val.testBit 1) ^^
          (u.val.testBit 2 && t.val.testBit 2))) ≠
        (a' ^^ ((u'.val.testBit 0 && t.val.testBit 0) ^^ (u'.val.testBit 1 && t.val.testBit 1) ^^
          (u'.val.testBit 2 && t.val.testBit 2)))) ∧
    (∀ z : Fin 4 → Bool, ∃ a : Bool, ∃ u : Fin 8, ∀ k : Fin 4,
      (a ^^ ((u.val.testBit 0 && (![3, 5, 6, 7] k : Fin 8).val.testBit 0) ^^
        (u.val.testBit 1 && (![3, 5, 6, 7] k : Fin 8).val.testBit 1) ^^
        (u.val.testBit 2 && (![3, 5, 6, 7] k : Fin 8).val.testBit 2))) = z k) ∧
    (∀ (a : Bool) (u : Fin 8),
      ((∀ k : Fin 4, (a ^^ ((u.val.testBit 0 && (![3, 5, 6, 7] k : Fin 8).val.testBit 0) ^^
        (u.val.testBit 1 && (![3, 5, 6, 7] k : Fin 8).val.testBit 1) ^^
        (u.val.testBit 2 && (![3, 5, 6, 7] k : Fin 8).val.testBit 2))) = false) ↔ (a = false ∧ u = 0)) ∧
      ((∀ k : Fin 4, (a ^^ ((u.val.testBit 0 && (![3, 5, 6, 7] k : Fin 8).val.testBit 0) ^^
        (u.val.testBit 1 && (![3, 5, 6, 7] k : Fin 8).val.testBit 1) ^^
        (u.val.testBit 2 && (![3, 5, 6, 7] k : Fin 8).val.testBit 2))) = true) ↔ (a = true ∧ u = 0))) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
