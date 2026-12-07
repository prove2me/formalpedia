-- Prove2me | solution 2 for GreedyUniformity.mixedSpider_armPatterns_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:26:54.793917+00:00
-- url     : https://prove2.me/submissions/4fca7fec-7d8f-4776-a7c1-099ae0ea6959

module
public import Definitions.hex_dd.hex_bd.Def_GreedyUniformity_MixedSpiderMIS
public import Mathlib.Data.Nat.Choose.Sum
public import Definitions.hex_7b.hex_97.Def_GreedyUniformity_MixedSpiderFormula
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity
theorem solution
    (k j : ℕ) :
    ((Finset.univ : Finset (Finset (Fin k))).filter
      (fun S => S.card = j)).card = k.choose j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
