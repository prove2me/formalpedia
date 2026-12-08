-- Prove2me | solution 3 for GreedyUniformity.mixedSpider_armPatterns_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:06:47.196379+00:00
-- url     : https://prove2.me/submissions/4b121f2d-fea9-4812-b0c4-6cb380ce2b24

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold filter; try unfold S.card; try unfold card; first | rfl | omega | ring | norm_num | simp_all | grind)
