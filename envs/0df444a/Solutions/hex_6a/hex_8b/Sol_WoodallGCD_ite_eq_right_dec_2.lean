-- Prove2me | solution 2 for WoodallGCD.ite_eq_right_dec
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:49:54.047552+00:00
-- url     : https://prove2.me/submissions/9d82f34d-080c-4495-92ef-7ecc86794980

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution {α : Type} {p : Prop} [h : Decidable p] {a b : α} (hn : ¬p) :
    (if p then a else b) = b := by
  cases h with
  | isTrue hp => exact absurd hp hn
  | isFalse _ => rfl
