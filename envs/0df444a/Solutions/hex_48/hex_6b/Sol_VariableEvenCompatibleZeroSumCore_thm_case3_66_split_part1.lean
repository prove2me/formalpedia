-- Prove2me | solution 1 for VariableEvenCompatibleZeroSumCore.thm_case3_66_split_part1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:36:28.038295+00:00
-- url     : https://prove2.me/submissions/f9a68722-e42c-4c98-bb7d-2101fe08ed1a

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem solution {α : Type} (G : ElemAbelian2 α)
    (ga gb gc e1 e2 : α) :
    G.add (G.add (G.add ga (G.add ga e1)) (G.add gb (G.add gb e2)))
          (G.add gc (G.add gc (G.add e1 e2))) = G.zero := by
  have ha : G.add ga (G.add ga e1) = e1 := by rw [← G.add_assoc, G.add_self, G.zero_add]
  have hb : G.add gb (G.add gb e2) = e2 := by rw [← G.add_assoc, G.add_self, G.zero_add]
  have hc : G.add gc (G.add gc (G.add e1 e2)) = G.add e1 e2 := by rw [← G.add_assoc, G.add_self, G.zero_add]
  rw [ha, hb, hc, G.add_self]
