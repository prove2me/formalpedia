-- Prove2me | solution 1 for BassanSimonSkermanSpiro2026.edgesBetween_le_vol
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:46:56.250206+00:00
-- url     : https://prove2.me/submissions/c0060830-067a-4f8c-86bc-534a8b63d09d

import Definitions.hex_37.hex_27.Def_BassanSimonSkermanSpiro2026_Defs
import Mathlib
open BassanSimonSkermanSpiro2026

theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) : edgesBetween G S T ≤ vol G S := by
  unfold edgesBetween vol
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_le_sum
  intro u _
  rw [← Finset.card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_le_card
  intro v hv
  simp only [Finset.mem_filter] at hv
  simp [hv.2]

