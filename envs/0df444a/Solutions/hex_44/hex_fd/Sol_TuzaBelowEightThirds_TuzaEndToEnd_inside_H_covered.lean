-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.inside_H_covered
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:44:03.783842+00:00
-- url     : https://prove2.me/submissions/2ea5341e-9956-4c34-930a-4c9481e59a87

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Std
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1
import Definitions.hex_37.hex_ef.Def_TuzaBelowEightThirds_TuzaSection34_part2
import Theorems.hex_04.hex_99.Thm_TuzaBelowEightThirds_TuzaEndToEnd_initRules_add_zeroFree_covers_zeroFree_gate
import Theorems.hex_60.hex_87.Thm_TuzaBelowEightThirds_TuzaEndToEnd_isFreePage_iff_exists_freeApex
import Theorems.hex_72.hex_be.Thm_TuzaBelowEightThirds_TuzaEndToEnd_checkRules_covers_checkTri

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section BridgeLemmas

variable {V : Type*} [DecidableEq V]


theorem isFreePageA_iff_isFreePage {G : SimpleGraph V} {lt : LexTriple G}
    {q F : Finset V} (hq : q ∈ lt.Q) :
    IsFreePageA G lt.O lt.A lt.P q F ↔ IsFreePage lt q F := by
  have hred : redCount lt.O q = 1 := (mem_Q_iff.mp hq).2
  have hbase_eq : sourceBaseSet lt.O q = {sourceBase lt.O q hred} :=
    sourceBaseSet_eq_singleton hred
  constructor
  · rintro ⟨hFH, e, heq, heRed, heF, hother⟩
    have he_in_base : e ∈ sourceBaseSet lt.O q := Finset.mem_sdiff.mpr ⟨heq, heRed⟩
    rw [hbase_eq, Finset.mem_singleton] at he_in_base
    refine ⟨hq, hFH, ?_, ?_⟩
    · rw [hbase_eq, Finset.singleton_subset_iff, ← he_in_base]
      exact heF
    · intro e' he'
      rw [Finset.mem_sdiff, hbase_eq, Finset.mem_singleton, ← he_in_base] at he'
      exact Finset.mem_sdiff.mpr (hother e' he'.1 he'.2)
  · rintro ⟨_, hFH, hbase_sub, hsides⟩
    refine ⟨hFH, sourceBase lt.O q hred, sourceBase_mem_triEdges hred,
      sourceBase_isRed hred, hbase_sub (by rw [hbase_eq]; simp), ?_⟩
    intro e' he'F he'ne
    have hmem : e' ∈ triEdges F \ sourceBaseSet lt.O q := by
      rw [hbase_eq]
      exact Finset.mem_sdiff.mpr ⟨he'F, by simp [he'ne]⟩
    exact Finset.mem_sdiff.mp (hsides hmem)

theorem zeroFreePageSources_eq_zeroFreeSources [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (lt : LexTriple G) :
    zeroFreePageSources G lt.O lt.A lt.P = zeroFreeSources lt := by
  classical
  ext q
  simp only [zeroFreePageSources, zeroFreeSources, Finset.mem_filter, LexTriple.Q]
  constructor
  · rintro ⟨hq, hno⟩
    refine ⟨hq, Finset.eq_empty_iff_forall_notMem.mpr fun x hx => hno ?_⟩
    exact ⟨freePageOf lt.O q x, (isFreePageA_iff_isFreePage hq).mpr (mem_freeApices_iff.mp hx)⟩
  · rintro ⟨hq, hemp⟩
    refine ⟨hq, fun ⟨F, hFA⟩ => ?_⟩
    obtain ⟨x, hx, _⟩ := isFreePage_iff_exists_freeApex.mp ((isFreePageA_iff_isFreePage hq).mp hFA)
    rw [hemp] at hx
    exact Finset.notMem_empty x hx

end BridgeLemmas


section SetAsideExclusions

variable {V : Type*} [DecidableEq V]


end SetAsideExclusions


section CheckRules

variable {V : Type*} [DecidableEq V]


end CheckRules


section SetAsideCap

variable {V : Type*} [DecidableEq V]


end SetAsideCap


end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {T : Finset V} (hTH : lt.H.IsNClique 3 T) (c : V → Bool) :
    ¬ Disjoint (triEdges T)
      (firedEdges (initRules G lt.O lt.A (Q lt.O lt.P) ++
        zeroFreePageGateRules G lt.O lt.A lt.P ++ checkRules lt) c) := by
  by_cases hinit : Disjoint (triEdges T) (firedEdges (initRules G lt.O lt.A (Q lt.O lt.P)) c)
  · have hred_le1 := lt.H_redCount_le_one hTH
    by_cases hred0 : redCount lt.O T = 0
    · exfalso
      have hsub : triEdges T ⊆ E_init G lt.O lt.A (Q lt.O lt.P) := fun e he =>
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (redCount_eq_zero_iff.mp hred0 he)))
      exact initRules_covers_sub_E_init lt.O lt.A (Q lt.O lt.P) hTH.card_eq hsub c hinit
    · have hred1 : redCount lt.O T = 1 := by omega
      by_cases hbase : Disjoint (triEdges T) (allSelectedBases lt)
      · by_cases hzero : Disjoint (triEdges T) (zeroFreeGates lt)
        · have hJ : IsCheckTri lt T := ⟨hTH, hred1, hbase, hzero⟩
          have hhit := checkRules_covers_checkTri lt hJ hinit
          intro hdisj
          exact hhit (hdisj.mono_right (by rw [firedEdges_append]; exact Finset.subset_union_right))
        · rw [Finset.not_disjoint_iff] at hzero
          obtain ⟨e, heT, heZG⟩ := hzero
          obtain ⟨q, hq0, heq⟩ := Finset.mem_biUnion.mp heZG
          have hq0A : q ∈ zeroFreePageSources G lt.O lt.A lt.P :=
            (zeroFreePageSources_eq_zeroFreeSources lt).symm ▸ hq0
          have hmeet : ¬ Disjoint (triEdges T) (sourceGatesA lt.O q) :=
            fun hd => Finset.disjoint_left.mp hd heT heq
          have hhit := initRules_add_zeroFree_covers_zeroFree_gate lt hq0A hmeet c
          have hsub_f : firedEdges (initRules G lt.O lt.A (Q lt.O lt.P) ++
              zeroFreePageGateRules G lt.O lt.A lt.P) c ⊆
              firedEdges (initRules G lt.O lt.A (Q lt.O lt.P) ++
                zeroFreePageGateRules G lt.O lt.A lt.P ++ checkRules lt) c := by
            rw [firedEdges_append (initRules G lt.O lt.A (Q lt.O lt.P) ++
              zeroFreePageGateRules G lt.O lt.A lt.P) (checkRules lt)]
            exact Finset.subset_union_left
          intro hdisj
          exact hhit (hdisj.mono_right hsub_f)
      · exfalso
        -- T uses a selected base, so all 3 edges of T lie in E_init
        rw [Finset.not_disjoint_iff] at hbase
        obtain ⟨eb, hebT, hebB⟩ := hbase
        obtain ⟨q, hqQ, hebq⟩ := Finset.mem_biUnion.mp hebB
        have hebRed : isRed lt.O eb := (Finset.mem_sdiff.mp hebq).2
        have hsub : triEdges T ⊆ E_init G lt.O lt.A (Q lt.O lt.P) := by
          intro e heT
          by_cases heO : e ∈ packEdges lt.O
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ heO))
          · -- Both e and eb lie in triEdges T \ packEdges lt.O, which has card 1
            obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp hred1
            have hm1 : e ∈ triEdges T \ packEdges lt.O := Finset.mem_sdiff.mpr ⟨heT, heO⟩
            have hm2 : eb ∈ triEdges T \ packEdges lt.O := Finset.mem_sdiff.mpr ⟨hebT, hebRed⟩
            rw [he0, Finset.mem_singleton] at hm1 hm2
            have he_eq : e = eb := hm1.trans hm2.symm
            rw [he_eq]
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨q, hqQ, hebq⟩))
        exact initRules_covers_sub_E_init lt.O lt.A (Q lt.O lt.P) hTH.card_eq hsub c hinit
  · intro hdisj
    exact hinit (hdisj.mono_right (by
      rw [firedEdges_append, firedEdges_append]
      exact Finset.subset_union_left.trans Finset.subset_union_left))
