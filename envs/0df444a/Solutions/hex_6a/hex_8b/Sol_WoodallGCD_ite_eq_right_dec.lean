-- Prove2me | solution 1 for WoodallGCD.ite_eq_right_dec
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:46:40.860189+00:00
-- url     : https://prove2.me/submissions/c146762c-cb13-460b-b0eb-74f798b487fd

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution {α : Type} {p : Prop} [h : Decidable p] {a b : α} (hn : ¬p) :
    (if p then a else b) = b := by simp [hn]
