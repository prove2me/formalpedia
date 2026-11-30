-- Prove2me | solution 4 for FiniteMagmaE677.fixer_unique
-- status  : ACCEPTED   (prove)
-- author  : @moona3k
-- created : 2026-10-07T06:00:43.467158+00:00
-- url     : https://prove2.me/submissions/2ed524f5-0c4f-47c3-864e-1e74f8d03dd5

import Definitions.hex_b7.hex_3d.Def_FiniteMagmaE677
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

universe u

theorem solution {α : Type u} [Fintype α] (op : α → α → α)
    (h : FiniteMagmaE677.E677 op) (x y : α) (hfix : op y x = x) :
    y = op (op x x) x := by
  have hinj (z : α) : Function.Injective (op z) := by
    apply Finite.injective_iff_surjective.mpr
    intro a
    exact ⟨op a (op (op z a) z), (h a z).symm⟩
  have inv_at_x : op y (op x (op x y)) = x := by
    have hi := (h x y).symm
    rwa [hfix] at hi
  have hx_xy := hinj y (hfix.trans inv_at_x.symm)
  exact hinj x (hinj x (hx_xy.symm.trans (h x x)))
