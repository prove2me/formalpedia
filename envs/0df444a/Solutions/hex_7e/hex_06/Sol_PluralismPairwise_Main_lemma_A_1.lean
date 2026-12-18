-- Prove2me | solution 1 for PluralismPairwise.Main.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:11:23.191388+00:00
-- url     : https://prove2.me/submissions/5a1022a7-430b-4173-9516-cc8158f9093c

import Definitions.hex_2a.hex_a6.Def_PluralismPairwise_Main_Core

open PluralismPairwise.Main

theorem solution {X : Type*} [Fintype X] [DecidableEq X] {Y : X → Type*} [∀ x, Fintype (Y x)]
    {I : Type*} [Fintype I] (phi : RuleAggregator (Rule X Y))
    (hunanimous : Unanimous phi) (M : PriorityModel I (Rule X Y))
    (hmodel : IsPriorityModel M) (hnorm : IsNormalized M)
    (q : Query X Y) (delta : I → ℝ)
    (hgap : ∀ j F, gap M j F q = delta j) :
    decisiveness phi M q = ∑ j, M.weight j * delta j := by
  have hswap : ∀ j F, gap M j F q.swap = -delta j := by
    intro j F
    rw [← hgap j F]
    simp only [gap, Query.swap]
    ring
  unfold decisiveness directionalMinus directionalPlus
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : (fun F => gap M j F q) = fun _ => delta j := funext fun F => hgap j F
  have e2 : (fun F => gap M j F q.swap) = fun _ => -delta j := funext fun F => hswap j F
  rw [e1, e2, hunanimous, hunanimous, ← mul_sub]
  congr 1
  unfold PluralismPairwise.Main.posPart
  rcases le_total 0 (delta j) with hd | hd
  · rw [max_eq_left hd, max_eq_right (by linarith)]; ring
  · rw [max_eq_right hd, max_eq_left (by linarith)]; ring
