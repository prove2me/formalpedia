-- Prove2me | solution 1 for Airr_80HVKY.PermanentCat0Cartier.f4_nontrivial_cartier_residue_twist
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:56:06.272267+00:00
-- url     : https://prove2.me/submissions/43efa268-1917-4fdd-a1c1-9d9c478f7085

import Definitions.hex_fd.hex_38.Def_PermanentCat0Cartier_80HVKY

open Airr_80HVKY.PermanentCat0Cartier Airr_80HVKY.PermanentCat0Cartier.CommRing Airr_80HVKY PermanentCat0Cartier CommRing

theorem solution :
    let alpha : F4 := (false, true)
    let alphaPlus1 : F4 := (true, true)
    (f4Frob alpha = alphaPlus1) ∧
    (alphaPlus1 ≠ alpha) ∧
    (∀ x : F4, f4Frob (f4Frob x) = x) ∧
    (∀ x y : F4, f4Frob (f4Add x y) = f4Add (f4Frob x) (f4Frob y)) ∧
    (∀ x y : F4, f4Frob (f4Mul x y) = f4Mul (f4Frob x) (f4Frob y)) := by
  intro alpha alphaPlus1
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩; cases a <;> cases b <;> decide
  · rintro ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> decide
  · rintro ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> decide
