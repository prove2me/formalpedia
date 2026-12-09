-- Prove2me | solution 1 for FftLogExpCore.controlled_swap_order4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:54:13.276117+00:00
-- url     : https://prove2.me/submissions/3ffeb329-04c6-4024-9b5b-6ae9bc93221a

import Definitions.hex_8c.hex_ba.Def_FftLogExpCore_8DAB2R

open FftLogExpCore

theorem solution (x y : Int) :
    shearSwap x y = (y, -x) ∧
    (let p := shearSwap x y; p.1 * p.1 + p.2 * p.2 = x * x + y * y) ∧
    (let p1 := shearSwap x y
     let p2 := shearSwap p1.1 p1.2
     let p3 := shearSwap p2.1 p2.2
     shearSwap p3.1 p3.2 = (x, y)) := by
  have hstep : ∀ u v : Int, shearSwap u v = (v, -u) := by
    intro u v
    unfold shearSwap
    dsimp only
    apply Prod.ext <;> omega
  refine ⟨hstep x y, ?_, ?_⟩
  · rw [hstep x y]; dsimp only; rw [Int.neg_mul_neg]; omega
  · dsimp only
    rw [hstep x y, hstep y (-x), hstep (-x) (-y), hstep (-y) (-(-x))]
    apply Prod.ext <;> omega
