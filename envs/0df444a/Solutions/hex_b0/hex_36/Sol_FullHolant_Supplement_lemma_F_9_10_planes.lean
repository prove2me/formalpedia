-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_9_10_planes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:09:49.019435+00:00
-- url     : https://prove2.me/submissions/a3eb0718-9ab0-4b85-ad71-7d91584772ec

import Mathlib

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 2000000
set_option synthInstance.maxSize 1000000

theorem solution :
    (∀ S : Finset (Fin 8), S.card = 4 →
      ((∃ a : Bool, ∃ u : Fin 8, u ≠ 0 ∧ ∀ t : Fin 8,
          (t ∈ S ↔ (a ^^ ((u.val.testBit 0 && t.val.testBit 0) ^^
            (u.val.testBit 1 && t.val.testBit 1) ^^ (u.val.testBit 2 && t.val.testBit 2))) = true)) ↔
        ∀ b : Fin 3, Even (S.filter (fun t => t.val.testBit b.val)).card)) ∧
    ((Finset.univ.filter (fun S : Finset (Fin 8) =>
        S.card = 4 ∧ ∀ b : Fin 3, Even (S.filter (fun t => t.val.testBit b.val)).card)).card = 14) ∧
    (∀ S : Finset (Fin 8), S.card = 4 → ∀ p q : Fin 8, p ∈ S → q ∉ S →
      ((∀ t : Fin 8, t ≠ p → t ≠ q →
          (t ∈ S.erase p ↔ Fin.ofNat 8 (t.val ^^^ (p.val ^^^ q.val)) ∉ S.erase p)) ↔
        ((∀ b : Fin 3, Even (S.filter (fun t => t.val.testBit b.val)).card) ∨
          (∀ b : Fin 3, (¬ Even (S.filter (fun t => t.val.testBit b.val)).card ↔
            (p.val ^^^ q.val).testBit b.val))))) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
