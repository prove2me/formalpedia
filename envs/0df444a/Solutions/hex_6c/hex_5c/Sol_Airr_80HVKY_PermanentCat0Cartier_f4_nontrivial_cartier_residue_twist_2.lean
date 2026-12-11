-- Prove2me | solution 2 for Airr_80HVKY.PermanentCat0Cartier.f4_nontrivial_cartier_residue_twist
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:29:33.126373+00:00
-- url     : https://prove2.me/submissions/c76cdd8b-b296-4d85-a45b-f14590ce2cfa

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
  refine ⟨rfl, by decide, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩; cases a <;> cases b <;> rfl
  · rintro ⟨a1, b1⟩ ⟨a2, b2⟩; cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> rfl
  · rintro ⟨a1, b1⟩ ⟨a2, b2⟩; cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> rfl
