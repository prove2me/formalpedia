-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.set_aside_groups_bound
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:44:10.687189+00:00
-- url     : https://prove2.me/submissions/1b9de238-dc56-4a68-afa4-444cf60d839e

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
import Definitions.hex_70.hex_74.Def_TuzaBelowEightThirds_TuzaAppendixA_part2
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1
import Definitions.hex_37.hex_ef.Def_TuzaBelowEightThirds_TuzaSection34_part2
import Theorems.hex_60.hex_87.Thm_TuzaBelowEightThirds_TuzaEndToEnd_isFreePage_iff_exists_freeApex
import Theorems.hex_08.hex_2c.Thm_TuzaBelowEightThirds_TuzaEndToEnd_untouched_boundary_source_and_free_page
import Theorems.hex_68.hex_ec.Thm_TuzaBelowEightThirds_TuzaEndToEnd_link_at_most_one_untouched_boundary
import Theorems.hex_29.hex_96.Thm_TuzaBelowEightThirds_TuzaEndToEnd_repeated_source_no_untouched_boundary
import Theorems.hex_28.hex_9a.Thm_TuzaBelowEightThirds_TuzaEndToEnd_corresponding_side_lemma_graph
import Theorems.hex_cc.hex_35.Thm_TuzaBelowEightThirds_TuzaEndToEnd_private_link_no_set_aside
import Theorems.hex_0e.hex_02.Thm_TuzaBelowEightThirds_TuzaEndToEnd_delta_ge4_set_aside_center_mem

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


/-- Corollary 3.4 on `SimpleGraph V`: if a singleton-group source `q ∈ Q_L lt`
supplies a set-aside boundary triangle `Theta`, then `q ∈ Q_L_safe lt`. -/
theorem set_aside_in_Q_L_safe [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {Theta : Finset V}
    (hTheta : IsSetAsideBoundary G lt.O lt.A lt.P Theta)
    (hq_QL : boundarySource lt.O lt.P Theta ∈ Q_L lt) :
    boundarySource lt.O lt.P Theta ∈ Q_L_safe lt := by
  set q := boundarySource lt.O lt.P Theta
  set R' := posOfBoundary lt.O lt.A Theta
  have hq_single : q ∈ singleSources lt := Q_L_subset_singleSources lt hq_QL
  have hqQ : q ∈ lt.Q := singleSources_subset_Q lt hq_single
  have hnot_priv : ¬ IsPrivateSource lt q := private_link_no_set_aside lt hTheta
  obtain ⟨R, hRp, hqR⟩ := (mem_links_iff.mp hTheta.2.2).2
  rw [Finset.not_disjoint_iff] at hqR
  obtain ⟨eg, heg_q, heg_R⟩ := hqR
  have heg_gate : eg ∈ sourceGates lt.O q :=
    Finset.mem_inter.mpr ⟨heg_q, mem_packEdges_iff.mpr ⟨R, pairedRoots_subset _ _ hRp, heg_R⟩⟩
  obtain ⟨a, b, z, hab, haz, hbz, rfl, hq_eq, _, hbase, _, hverts, hapex, _, _, _⟩ :=
    source_destruct_of_gate (lt.Q_pack_G.1 q hqQ).card_eq (mem_Q_iff.mp hqQ).2 heg_gate
  obtain ⟨x, hfree⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hq_single).2
  have ⟨hbx_R', _⟩ := corresponding_side_lemma_graph lt hTheta rfl rfl
    hab haz hbz hq_eq hbase hverts hfree hRp heg_R
  have hx_mem : x ∈ freeApices lt q := by rw [hfree]; simp
  obtain ⟨_, hxb, _, _, _, _, _, _⟩ := freePage_destruct hq_eq hbase hverts hab hx_mem
  rw [mem_Q_L_safe_iff hverts hapex hfree]
  refine ⟨hq_QL, hnot_priv, ?_, ?_⟩
  · intro hazx_unp
    rw [← unpairedRoots_eq_unpairedRootsB] at hazx_unp
    have haz_in : s(a, z) ∈ triEdges ({a, z, x} : Finset V) :=
      mem_triEdges_mk_iff.mpr ⟨by simp, by simp, haz⟩
    have hEq := owner_eq_of_mem_triEdges lt.valid.O_pack
      (unpairedRoots_subset _ _ hazx_unp) (pairedRoots_subset _ _ hRp) haz_in heg_R
    exact (Finset.mem_sdiff.mp hazx_unp).2 (hEq ▸ hRp)
  · intro hbzx_unp
    rw [← unpairedRoots_eq_unpairedRootsB] at hbzx_unp
    have hR'p : R' ∈ pairedRoots lt.O lt.A := untouchedPairedRoots_subset _ _ _ hTheta.2.1
    have hbx_in : s(b, x) ∈ triEdges ({b, z, x} : Finset V) :=
      mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hxb.symm⟩
    have hEq := owner_eq_of_mem_triEdges lt.valid.O_pack
      (unpairedRoots_subset _ _ hbzx_unp) (pairedRoots_subset _ _ hR'p) hbx_in hbx_R'
    exact (Finset.mem_sdiff.mp hbzx_unp).2 (hEq ▸ hR'p)

end SetAsideExclusions


section CheckRules

variable {V : Type*} [DecidableEq V]


end CheckRules


section SetAsideCap

variable {V : Type*} [DecidableEq V]


/-- Every set-aside boundary triangle `T` has its `boundarySource` in `singleSources lt`. -/
theorem set_aside_source_single [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {T : Finset V} (hT : IsSetAsideBoundary G lt.O lt.A lt.P T) :
    boundarySource lt.O lt.P T ∈ singleSources lt := by
  classical
  have hspec := untouched_boundary_source_and_free_page lt hT.1 hT.2.1
  have hqQ : boundarySource lt.O lt.P T ∈ lt.Q := hspec.1
  have hnot_rep : boundarySource lt.O lt.P T ∉ repeatedSources lt :=
    fun hrep => repeated_source_no_untouched_boundary lt hT.1 hT.2.1 hrep
  have hnot_zero : boundarySource lt.O lt.P T ∉ zeroFreeSources lt := by
    intro h0
    rw [← zeroFreePageSources_eq_zeroFreeSources lt] at h0
    exact (Finset.mem_filter.mp h0).2 hspec.2.2.1
  have hpart := Q_eq_source_partition lt
  rw [hpart, Finset.mem_union, Finset.mem_union] at hqQ
  rcases hqQ with (h0 | hs) | hr
  · exact (hnot_zero h0).elim
  · exact hs
  · exact (hnot_rep hr).elim


end SetAsideCap


end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (S_rem : Finset (Finset V))
    (hS_sa : S_rem ⊆ setAsideBoundaries G lt.O lt.A lt.P)
    (hS_disj : ∀ T ∈ S_rem, Disjoint (triEdges T) (crossCoveredGates lt)) :
    ∑ R' ∈ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P),
      min (S_rem.filter (fun T => posOfBoundary lt.O lt.A T = R')).card 2 ≤
      (Q_L_safe lt).card + 2 * (size24Groups lt).length + 3 * (size3Groups lt).length := by
  classical
  let UT := untouchedPairedRoots lt.O lt.A (Q lt.O lt.P)
  let Gset := (greedyGroups lt).toFinset
  have hspec := greedyGroups_spec lt
  have hnodup : (greedyGroups lt).Nodup := List.Nodup.of_map PageGroup.center hspec.centers_nodup
  -- Distinct groups in `greedyGroups lt` have disjoint `sources`
  have hdisj_groups : ∀ g₁ ∈ Gset, ∀ g₂ ∈ Gset, g₁ ≠ g₂ → Disjoint g₁.sources g₂.sources := by
    intro g₁ hg1 g₂ hg2 hne
    obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hg1)
    obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hg2)
    have hine : i1 ≠ i2 := fun h => hne (by congr 1)
    rcases Nat.lt_or_gt_of_ne hine with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hspec.pairwise_disjoint i1 i2 hi1 hi2 hlt
    · exact (List.pairwise_iff_getElem.mp hspec.pairwise_disjoint i2 i1 hi2 hi1 hgt).symm
  -- Per-(group, untouched root) slice of `S_rem`
  let S_gR : PageGroup V → Finset V → Finset (Finset V) := fun g R' =>
    (S_rem.filter (fun T => posOfBoundary lt.O lt.A T = R')).filter
      (fun T => boundarySource lt.O lt.P T ∈ g.sources)
  -- For each `R' ∈ UT`, `S_rem` at `R'` partitions cleanly over `g ∈ Gset`
  have hpart_R : ∀ R' ∈ UT,
      (S_rem.filter (fun T => posOfBoundary lt.O lt.A T = R')).card =
        ∑ g ∈ Gset, (S_gR g R').card := by
    intro R' _
    have hpw : Set.PairwiseDisjoint (Gset : Set (PageGroup V)) (fun g => S_gR g R') := by
      intro g₁ hg1 g₂ hg2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro T hT1 hT2
      exact Finset.disjoint_left.mp (hdisj_groups g₁ hg1 g₂ hg2 hne)
        (Finset.mem_filter.mp hT1).2 (Finset.mem_filter.mp hT2).2
    rw [← Finset.card_biUnion hpw]
    congr 1
    ext T
    simp only [S_gR, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro ⟨hTS, hpos⟩
      have hqs : boundarySource lt.O lt.P T ∈ singleSources lt :=
        set_aside_source_single lt (mem_setAsideBoundaries_iff.mp (hS_sa hTS))
      rw [← hspec.union_eq, mem_groupUnion_iff] at hqs
      obtain ⟨g, hgg, hqg⟩ := hqs
      exact ⟨g, List.mem_toFinset.mpr hgg, ⟨hTS, hpos⟩, hqg⟩
    · rintro ⟨_, _, hT', _⟩
      exact hT'
  -- Swap sums via `min_sum_le_sum_min_two`
  have hswap :
      ∑ R' ∈ UT, min (S_rem.filter (fun T => posOfBoundary lt.O lt.A T = R')).card 2 ≤
        ∑ g ∈ Gset, ∑ R' ∈ UT, min (S_gR g R').card 2 := by
    calc
      ∑ R' ∈ UT, min (S_rem.filter (fun T => posOfBoundary lt.O lt.A T = R')).card 2
          = ∑ R' ∈ UT, min (∑ g ∈ Gset, (S_gR g R').card) 2 :=
        Finset.sum_congr rfl (fun R' hR' => by rw [hpart_R R' hR'])
      _ ≤ ∑ R' ∈ UT, ∑ g ∈ Gset, min (S_gR g R').card 2 :=
        Finset.sum_le_sum (fun R' _ => min_sum_le_sum_min_two Gset (fun g => (S_gR g R').card))
      _ = ∑ g ∈ Gset, ∑ R' ∈ UT, min (S_gR g R').card 2 := Finset.sum_comm
  -- Define per-group cap: `(g.sources ∩ Q_L_safe lt).card + (0 if δ=1, 3 if δ=3, 2 if δ=2 or ≥4)`
  let cap23 : PageGroup V → ℕ := fun g =>
    if g.sources.card = 1 then 0 else if g.sources.card = 3 then 3 else 2
  let cap : PageGroup V → ℕ := fun g => (g.sources ∩ Q_L_safe lt).card + cap23 g
  -- Bound each group `g ∈ Gset`
  have hper_group : ∀ g ∈ Gset, ∑ R' ∈ UT, min (S_gR g R').card 2 ≤ cap g := by
    intro g hg
    have hg_list : g ∈ greedyGroups lt := List.mem_toFinset.mp hg
    have hpos_g : 1 ≤ g.sources.card := Finset.card_pos.mpr (hspec.nonempty_each g hg_list)
    let S_g := S_rem.filter (fun T => boundarySource lt.O lt.P T ∈ g.sources)
    -- `∑ R' ∈ UT, (S_gR g R').card = S_g.card`
    have hsum_Sg : ∑ R' ∈ UT, (S_gR g R').card = S_g.card := by
      have hpw : Set.PairwiseDisjoint (UT : Set (Finset V)) (fun R' => S_gR g R') := by
        intro R₁ _ R₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro T hT1 hT2
        have h1 : posOfBoundary lt.O lt.A T = R₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hT1).1).2
        have h2 : posOfBoundary lt.O lt.A T = R₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hT2).1).2
        exact hne (h1.symm.trans h2)
      rw [← Finset.card_biUnion hpw]
      congr 1
      ext T
      simp only [S_gR, S_g, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, ⟨hTS, _⟩, hqg⟩; exact ⟨hTS, hqg⟩
      · rintro ⟨hTS, hqg⟩
        have hTsa := mem_setAsideBoundaries_iff.mp (hS_sa hTS)
        exact ⟨posOfBoundary lt.O lt.A T, hTsa.2.1, ⟨hTS, rfl⟩, hqg⟩
    -- `S_g.card ≤ g.sources.card` via injectivity of `boundarySource` on `S_g`
    have hSg_le : S_g.card ≤ g.sources.card := by
      refine Finset.card_le_card_of_injOn (boundarySource lt.O lt.P) ?_ ?_
      · intro T hT; exact (Finset.mem_filter.mp hT).2
      · intro T₁ hT1 T₂ hT2 hbeq
        have h1 := mem_setAsideBoundaries_iff.mp (hS_sa (Finset.mem_filter.mp hT1).1)
        have h2 := mem_setAsideBoundaries_iff.mp (hS_sa (Finset.mem_filter.mp hT2).1)
        exact link_at_most_one_untouched_boundary lt h1.1 h2.1 h1.2.1 h2.2.1 hbeq h1.2.2
    have hle_Sg : ∑ R' ∈ UT, min (S_gR g R').card 2 ≤ S_g.card := by
      calc
        ∑ R' ∈ UT, min (S_gR g R').card 2
            ≤ ∑ R' ∈ UT, (S_gR g R').card := Finset.sum_le_sum (fun _ _ => min_le_left _ _)
        _ = S_g.card := hsum_Sg
    have hcases : g.sources.card = 1 ∨ g.sources.card = 2 ∨
        g.sources.card = 3 ∨ 4 ≤ g.sources.card := by omega
    rcases hcases with h1 | h2 | h3 | h4
    · -- Case δ = 1: singleton group
      by_cases hSg0 : S_g.card = 0
      · omega
      · obtain ⟨T0, hT0⟩ := Finset.card_pos.mp (by omega : 0 < S_g.card)
        have hT0_rem : T0 ∈ S_rem := (Finset.mem_filter.mp hT0).1
        have hq0_g : boundarySource lt.O lt.P T0 ∈ g.sources := (Finset.mem_filter.mp hT0).2
        have hT0_sa : IsSetAsideBoundary G lt.O lt.A lt.P T0 :=
          mem_setAsideBoundaries_iff.mp (hS_sa hT0_rem)
        have hq0_QL : boundarySource lt.O lt.P T0 ∈ Q_L lt := by
          rw [Q_L, mem_groupUnion_iff]
          exact ⟨g, List.mem_filter.mpr ⟨hg_list, decide_eq_true h1⟩, hq0_g⟩
        have hq0_safe : boundarySource lt.O lt.P T0 ∈ Q_L_safe lt :=
          set_aside_in_Q_L_safe lt hT0_sa hq0_QL
        have h1le : 1 ≤ (g.sources ∩ Q_L_safe lt).card :=
          Finset.card_pos.mpr ⟨boundarySource lt.O lt.P T0, Finset.mem_inter.mpr ⟨hq0_g, hq0_safe⟩⟩
        have hcap_ge : 1 ≤ cap g := by dsimp only [cap]; omega
        omega
    · -- Case δ = 2
      have hcap_ge : 2 ≤ cap g := by
        dsimp only [cap, cap23]
        simp only [h2, OfNat.ofNat_ne_one, ↓reduceIte]
        have : ¬ (2 = 3) := by omega
        simp only [this, ↓reduceIte]; omega
      omega
    · -- Case δ = 3
      have hcap_ge : 3 ≤ cap g := by
        dsimp only [cap, cap23]
        simp only [h3, OfNat.ofNat_ne_one, ↓reduceIte]
        omega
      omega
    · -- Case δ ≥ 4: all set-aside triangles of `g` land on the SAME untouched root `R0`!
      have hcap_ge : 2 ≤ cap g := by
        dsimp only [cap, cap23]
        have hn1 : ¬ (g.sources.card = 1) := by omega
        have hn3 : ¬ (g.sources.card = 3) := by omega
        simp only [hn1, hn3, ↓reduceIte]; omega
      by_cases hSg_ne : S_g.Nonempty
      · obtain ⟨T0, hT0⟩ := hSg_ne
        have hT0_rem : T0 ∈ S_rem := (Finset.mem_filter.mp hT0).1
        have hq0_g : boundarySource lt.O lt.P T0 ∈ g.sources := (Finset.mem_filter.mp hT0).2
        have hT0_sa : IsSetAsideBoundary G lt.O lt.A lt.P T0 :=
          mem_setAsideBoundaries_iff.mp (hS_sa hT0_rem)
        let R0 := posOfBoundary lt.O lt.A T0
        have hR0_UT : R0 ∈ UT := hT0_sa.2.1
        have hR0_O : R0 ∈ lt.O := pairedRoots_subset _ _ (untouchedPairedRoots_subset _ _ _ hR0_UT)
        have hc_R0 : g.center ∈ triEdges R0 :=
          delta_ge4_set_aside_center_mem lt hg_list h4 hT0_sa (hS_disj T0 hT0_rem) hq0_g
        have hzero_other : ∀ R' ∈ UT, R' ≠ R0 → min (S_gR g R').card 2 = 0 := by
          intro R' hR' hne
          have hemp : S_gR g R' = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro T hT
            have hT_filt := Finset.mem_filter.mp hT
            have hT_filt1 := Finset.mem_filter.mp hT_filt.1
            have hT_rem : T ∈ S_rem := hT_filt1.1
            have hT_pos : posOfBoundary lt.O lt.A T = R' := hT_filt1.2
            have hT_sa : IsSetAsideBoundary G lt.O lt.A lt.P T :=
              mem_setAsideBoundaries_iff.mp (hS_sa hT_rem)
            have hc_R' : g.center ∈ triEdges R' :=
              hT_pos ▸ delta_ge4_set_aside_center_mem lt hg_list h4 hT_sa
                (hS_disj T hT_rem) hT_filt.2
            have hR'_O : R' ∈ lt.O := pairedRoots_subset _ _ (untouchedPairedRoots_subset _ _ _ hR')
            exact hne (owner_eq_of_mem_triEdges lt.valid.O_pack hR'_O hR0_O hc_R' hc_R0)
          rw [hemp, Finset.card_empty]
          rfl
        rw [Finset.sum_eq_single R0 hzero_other (fun h => (h hR0_UT).elim)]
        exact (min_le_right _ _).trans hcap_ge
      · have hSg0 : S_g.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hSg_ne)
        omega
  -- Sum the two components of `cap` over `g ∈ Gset`
  have hsum_safe : ∑ g ∈ Gset, (g.sources ∩ Q_L_safe lt).card = (Q_L_safe lt).card := by
    have hpw : Set.PairwiseDisjoint (Gset : Set (PageGroup V)) (fun g => g.sources ∩ Q_L_safe lt) := by
      intro g₁ hg1 g₂ hg2 hne
      exact (hdisj_groups g₁ hg1 g₂ hg2 hne).mono Finset.inter_subset_left Finset.inter_subset_left
    rw [← Finset.card_biUnion hpw]
    congr 1
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · rintro ⟨_, _, _, hqs⟩; exact hqs
    · intro hqs
      have hq_single : q ∈ singleSources lt := Q_L_subset_singleSources lt (Q_L_safe_subset lt hqs)
      rw [← hspec.union_eq, mem_groupUnion_iff] at hq_single
      obtain ⟨g, hgg, hqg⟩ := hq_single
      exact ⟨g, List.mem_toFinset.mpr hgg, hqg, hqs⟩
  have hsum_cap23 : ∑ g ∈ Gset, cap23 g =
      2 * (size24Groups lt).length + 3 * (size3Groups lt).length := by
    have hlist_sum : ∑ g ∈ Gset, cap23 g = ((greedyGroups lt).map cap23).sum := by
      simp only [Gset, Finset.sum, List.toFinset_val, List.dedup_eq_self.mpr hnodup,
        Multiset.map_coe, Multiset.sum_coe]
    rw [hlist_sum]
    have haux : ∀ L : List (PageGroup V), (∀ g ∈ L, 1 ≤ g.sources.card) →
        (L.map cap23).sum =
          2 * (L.filter (fun g => decide (g.sources.card = 2 ∨ 4 ≤ g.sources.card))).length +
          3 * (L.filter (fun g => decide (g.sources.card = 3))).length := by
      intro L hL
      induction L with
      | nil => simp
      | cons g rest ih =>
        have hpos := hL g (List.mem_cons_self ..)
        have ih' := ih (fun x hx => hL x (List.mem_cons_of_mem g hx))
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        have hcases : g.sources.card = 1 ∨ g.sources.card = 2 ∨
            g.sources.card = 3 ∨ 4 ≤ g.sources.card := by omega
        rcases hcases with h1 | h2 | h3 | h4
        · have hc0 : cap23 g = 0 := by simp [cap23, h1]
          have hd1 : decide (g.sources.card = 2 ∨ 4 ≤ g.sources.card) = false := by simp; omega
          have hd2 : decide (g.sources.card = 3) = false := by simp; omega
          simp only [hc0, hd1, hd2, Bool.false_eq_true, ↓reduceIte, zero_add, ih']
        · have hc2 : cap23 g = 2 := by simp [cap23, h2]
          have hd1 : decide (g.sources.card = 2 ∨ 4 ≤ g.sources.card) = true := by simp; omega
          have hd2 : decide (g.sources.card = 3) = false := by simp; omega
          simp only [hc2, hd1, hd2, Bool.false_eq_true, ↓reduceIte, List.length_cons, ih']; omega
        · have hc3 : cap23 g = 3 := by simp [cap23, h3]
          have hd1 : decide (g.sources.card = 2 ∨ 4 ≤ g.sources.card) = false := by simp; omega
          have hd2 : decide (g.sources.card = 3) = true := by simp; omega
          simp only [hc3, hd1, hd2, Bool.false_eq_true, ↓reduceIte, List.length_cons, ih']; omega
        · have hc2 : cap23 g = 2 := by
            have hn1 : ¬ (g.sources.card = 1) := by omega
            have hn3 : ¬ (g.sources.card = 3) := by omega
            simp [cap23, hn1, hn3]
          have hd1 : decide (g.sources.card = 2 ∨ 4 ≤ g.sources.card) = true := by simp; omega
          have hd2 : decide (g.sources.card = 3) = false := by simp; omega
          simp only [hc2, hd1, hd2, Bool.false_eq_true, ↓reduceIte, List.length_cons, ih']; omega
    exact haux (greedyGroups lt) (fun g hg => Finset.card_pos.mpr (hspec.nonempty_each g hg))
  calc
    ∑ R' ∈ UT, min (S_rem.filter (fun T => posOfBoundary lt.O lt.A T = R')).card 2
        ≤ ∑ g ∈ Gset, ∑ R' ∈ UT, min (S_gR g R').card 2 := hswap
    _ ≤ ∑ g ∈ Gset, cap g := Finset.sum_le_sum hper_group
    _ = ∑ g ∈ Gset, (g.sources ∩ Q_L_safe lt).card + ∑ g ∈ Gset, cap23 g :=
      Finset.sum_add_distrib
    _ = (Q_L_safe lt).card + (2 * (size24Groups lt).length + 3 * (size3Groups lt).length) := by
      rw [hsum_safe, hsum_cap23]
    _ = (Q_L_safe lt).card + 2 * (size24Groups lt).length + 3 * (size3Groups lt).length := by ring
