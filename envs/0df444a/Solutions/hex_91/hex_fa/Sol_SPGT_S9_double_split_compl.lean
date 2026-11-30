-- Prove2me | solution 1 for SPGT.S9.double_split_compl
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:45:46.477434+00:00
-- url     : https://prove2.me/submissions/4622c2cb-4e44-4382-a72a-db34de369b98

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Definitions.hex_9a.hex_e9.Def_StrongPerfectGraph_DoubleSplit_IsStriation

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph StrongPerfectGraph.DoubleSplit
theorem S9_adj_iff {V : Type*} (G : SimpleGraph V) {x y : V} (h : x ≠ y) :
    G.Adj x y ↔ ¬ Gᶜ.Adj x y := by
  rw [SimpleGraph.compl_adj]; tauto

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h : IsDoubleSplit Gᶜ) : IsDoubleSplit G := by
  obtain ⟨m, n, hm, hn, e, h1, h2, h3, h4, h5⟩ := h
  have ne : ∀ a b, a ≠ b → e a ≠ e b := fun a b hab h => hab (e.injective h)
  refine ⟨n, m, hn, hm, (Equiv.sumComm _ _).trans e, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl]
    rw [S9_adj_iff G (ne _ _ (by simp))]; exact h2 i
  · intro j
    simp only [Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inr]
    exact (h1 j).2
  · intro i k hik s t
    simp only [Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl]
    exact (h4 i k hik s t).2
  · intro j k hjk s t
    simp only [Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inr]
    rw [S9_adj_iff G (ne _ _ (by simp [hjk]))]; exact h3 j k hjk s t
  · intro i j
    simp only [Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr]
    have d : ∀ s t, e (Sum.inr (i, s)) ≠ e (Sum.inl (j, t)) := fun s t => ne _ _ (by simp)
    rw [S9_adj_iff G (d _ _), S9_adj_iff G (d _ _), S9_adj_iff G (d _ _), S9_adj_iff G (d _ _)]
    simp only [not_not]
    rcases h5 j i with ⟨a, b, c, d'⟩ | ⟨a, b, c, d'⟩
    · right; exact ⟨fun x => d' x.symm, fun x => c x.symm, a.symm, b.symm⟩
    · left; exact ⟨fun x => c x.symm, fun x => d' x.symm, b.symm, a.symm⟩
