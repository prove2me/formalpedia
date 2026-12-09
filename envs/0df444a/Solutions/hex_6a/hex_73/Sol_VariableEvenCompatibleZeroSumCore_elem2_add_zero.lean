-- Prove2me | solution 1 for VariableEvenCompatibleZeroSumCore.elem2_add_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:35:04.168005+00:00
-- url     : https://prove2.me/submissions/4e84910e-07d6-497b-8a46-f09ea951991a

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem solution {α : Type} (G : ElemAbelian2 α) (a : α) :
    G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]
