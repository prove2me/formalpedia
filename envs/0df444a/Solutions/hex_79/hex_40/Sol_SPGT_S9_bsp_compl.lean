-- Prove2me | solution 1 for SPGT.S9.bsp_compl
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:45:46.453138+00:00
-- url     : https://prove2.me/submissions/91f60895-7042-4b59-8e4d-b3e1fbdd1816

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

theorem S9_head_ne_last {V : Type*} (p : List V) (hnd : p.Nodup) (hl : Odd (p.length - 1))
    (u v : V) (hu : p.head? = some u) (hv : p.getLast? = some v) : u ≠ v := by
  rcases p with _ | ⟨a, t⟩
  · simp at hu
  · simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    have ht : t ≠ [] := by
      rintro rfl; simp at hl
    obtain ⟨b, t', rfl⟩ := List.exists_cons_of_ne_nil ht
    rw [List.getLast?_cons_cons] at hv
    intro h
    subst h
    have hmem : a ∈ b :: t' := List.mem_of_getLast? hv
    exact (List.nodup_cons.mp hnd).1 hmem

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h : AdmitsBalancedSkewPartition Gᶜ) : AdmitsBalancedSkewPartition G := by
  obtain ⟨A, B, ⟨hd, hu, hA, hB⟩, hb1, hb2⟩ := h
  refine ⟨B, A, ⟨hd.symm, by rw [Set.union_comm]; exact hu, by rwa [compl_compl] at hB, hA⟩, ?_, ?_⟩
  · intro p u v hp hodd hpu hpv huB hvB hadj hint
    apply hb2 p u v (by rwa [compl_compl]) hodd hpu hpv huB hvB _ hint
    exact ⟨S9_head_ne_last p hp.2.1 hodd u v hpu hpv, hadj⟩
  · intro p u v hp hodd hpu hpv huA hvA hadj hint
    exact hb1 p u v hp hodd hpu hpv huA hvA (fun h' => h'.2 hadj) hint
