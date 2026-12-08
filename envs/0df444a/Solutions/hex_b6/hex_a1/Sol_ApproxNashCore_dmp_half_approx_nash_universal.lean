-- Prove2me | solution 1 for ApproxNashCore.dmp_half_approx_nash_universal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T20:13:31.394779+00:00
-- url     : https://prove2.me/submissions/8804daff-8618-4144-87ec-3d707134545e

import Definitions.hex_2b.hex_6d.Def_ApproxNashCore_8X7R1F

open ApproxNashCore

theorem solution {m n : Nat}
    (A B : Fin m → Fin n → Int) (P : Int)
    (i0 istar : Fin m) (jstar : Fin n)
    (hA0 : ∀ i j, 0 ≤ A i j) (hAP : ∀ i j, A i j ≤ P)
    (hB0 : ∀ i j, 0 ≤ B i j) (hBP : ∀ i j, B i j ≤ P)
    (hj_br : ∀ j : Fin n, B i0 j ≤ B i0 jstar)
    (hi_br : ∀ i : Fin m, A i jstar ≤ A istar jstar) :
    (∀ i : Fin m, 2 * A i jstar - (A i0 jstar + A istar jstar) ≤ P) ∧
    (∀ j : Fin n, (B i0 j + B istar j) - (B i0 jstar + B istar jstar) ≤ P) := by
  constructor
  · intro i
    have h1 := hi_br i
    have h2 := hA0 i0 jstar
    have h3 := hAP istar jstar
    omega
  · intro j
    have h1 := hj_br j
    have h2 := hBP istar j
    have h3 := hB0 istar jstar
    omega
