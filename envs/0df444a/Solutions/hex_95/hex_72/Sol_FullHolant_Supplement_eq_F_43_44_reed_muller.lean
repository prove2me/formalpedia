-- Prove2me | solution 1 for FullHolant.Supplement.eq_F_43_44_reed_muller
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:01:05.854688+00:00
-- url     : https://prove2.me/submissions/f3795bc5-2927-4408-b2b2-60be88b5b6e5

import Mathlib

set_option autoImplicit false

theorem solution :
    (∀ p q p' q' : Fin 8, p ≠ q → p' ≠ q' → p.val ^^^ q.val = p'.val ^^^ q'.val →
      ({p, q} : Finset (Fin 8)) ≠ {p', q'} → Disjoint ({p, q} : Finset (Fin 8)) {p', q'}) ∧
    (Finset.univ.filter (fun x : Fin 8 → Bool => ∃ a : Bool, ∃ u : Fin 8,
      x = fun t : Fin 8 => a ^^ ((u.val.testBit 0 && t.val.testBit 0) ^^
        (u.val.testBit 1 && t.val.testBit 1) ^^ (u.val.testBit 2 && t.val.testBit 2)))).card = 16 ∧
    (Finset.univ.filter (fun x : Fin 8 → Bool => ∃ a : Bool, ∃ u : Fin 8, u ≠ 0 ∧
      x = fun t : Fin 8 => a ^^ ((u.val.testBit 0 && t.val.testBit 0) ^^
        (u.val.testBit 1 && t.val.testBit 1) ^^ (u.val.testBit 2 && t.val.testBit 2)))).card = 14 ∧
    (∀ a : Bool, ∀ u : Fin 8, u ≠ 0 →
      (Finset.univ.filter (fun t : Fin 8 => (a ^^ ((u.val.testBit 0 && t.val.testBit 0) ^^
        (u.val.testBit 1 && t.val.testBit 1) ^^ (u.val.testBit 2 && t.val.testBit 2))) = true)).card = 4) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
