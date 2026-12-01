-- Prove2me | solution 1 for GreedyUniformity.mixedSpider_tuned_vertex_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:41:11.590955+00:00
-- url     : https://prove2.me/submissions/9f65f8a3-1d77-44e6-b62b-004e37735ac8

module
public import Definitions.hex_bc.hex_06.Def_GreedyUniformity_MixedSpiderAsymptotic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Definitions.hex_bb.hex_65.Def_GreedyUniformity_MixedSpiderOrderAsymptotic
public import Theorems.hex_bb.hex_b5.Thm_GreedyUniformity_mixedSpiderVertex_card
public import Theorems.hex_2d.hex_26.Thm_GreedyUniformity_mixedSpider_nat_lt_two_pow


set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
namespace GreedyUniformity
theorem _root_.solution (k : ℕ) :
    Fintype.card (MixedSpiderVertex k (mixedSpiderTunedL k)) =
      mixedSpiderTunedOrder k := by
  rw [mixedSpiderVertex_card]
  unfold mixedSpiderTunedL mixedSpiderTunedOrder
  have hk : k ≤ 2 ^ k := Nat.le_of_lt (mixedSpider_nat_lt_two_pow k)
  omega
end GreedyUniformity
