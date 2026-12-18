-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.checkRules_covers_checkTri
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:42:43.647008+00:00
-- url     : https://prove2.me/submissions/c5ca7a72-af72-4d04-9bcc-bec0aec8145f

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
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1
import Definitions.hex_37.hex_ef.Def_TuzaBelowEightThirds_TuzaSection34_part2
import Theorems.hex_9c.hex_33.Thm_TuzaBelowEightThirds_TuzaEndToEnd_IsCheckTri_card_checkSources_bounds
import Theorems.hex_05.hex_0c.Thm_TuzaBelowEightThirds_TuzaEndToEnd_two_gate_not_assigned_to_singleton
import Theorems.hex_0a.hex_b4.Thm_TuzaBelowEightThirds_TuzaEndToEnd_centralGroupRules_covers
import Theorems.hex_6d.hex_59.Thm_TuzaBelowEightThirds_TuzaEndToEnd_checkSources_subset_singleSources
import Theorems.hex_76.hex_07.Thm_TuzaBelowEightThirds_TuzaEndToEnd_private_two_gate_exclusive
import Theorems.hex_cb.hex_e3.Thm_TuzaBelowEightThirds_TuzaEndToEnd_private_source_checkTris

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section BridgeLemmas

variable {V : Type*} [DecidableEq V]


end BridgeLemmas


section SetAsideExclusions

variable {V : Type*} [DecidableEq V]


end SetAsideExclusions


section CheckRules

variable {V : Type*} [DecidableEq V]


 theorem privHingeRule_covers_aux [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {q J : Finset V} {a b z x : V}
    (hpriv : IsPrivateSource lt q)
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) (hax : a ≠ x) (hbx : b ≠ x) (hzx : z ≠ x)
    (hq_eq : q = {a, b, z}) (hbase : sourceBaseSet lt.O q = {s(a, b)})
    (hgates : sourceGates lt.O q = {s(a, z), s(b, z)})
    (hverts : sourceBaseVerts lt.O q = {a, b}) (hfree : freeApices lt q = {x})
    (hJ : IsCheckTri lt J) (hqJ : q ∈ checkSources lt J) {c : V → Bool}
    (huncov : Disjoint (triEdges J) (firedEdges (initRules G lt.O lt.A (Q lt.O lt.P)) c)) :
    ¬ Disjoint (triEdges J)
      (firedEdges [⟨s(z, x), fun c => (!isCross c s(z, x)) && (isCross c s(a, z) || isCross c s(b, z))⟩] c) := by
  have hx_mem : x ∈ freeApices lt q := by rw [hfree]; simp
  obtain ⟨_, _, _, _, _, _, hax_f, hbx_f⟩ := freePage_destruct hq_eq hbase hverts hab hx_mem
  have hJ_cases := (private_source_checkTris hpriv hab haz hbz hq_eq hbase hgates hverts hfree J).mp
    ⟨hJ, hqJ⟩
  have hfire : ((!isCross c s(z, x)) && (isCross c s(a, z) || isCross c s(b, z))) = true := by
    rcases hJ_cases with rfl | rfl
    · have hE := triEdges_triple haz hax hzx
      have haz_cr := checkTri_blue_crosses lt (by rw [hE]; simp)
        (Finset.mem_inter.mp (hgates ▸ Finset.mem_insert_self _ _)).2 huncov
      have hax_cr := checkTri_blue_crosses lt (by rw [hE]; simp)
        (Finset.mem_sdiff.mp hax_f).1 huncov
      have hzx_nc := noncross_of_two_cross c haz_cr hax_cr
      simp [hzx_nc, haz_cr]
    · have hE := triEdges_triple hbz hbx hzx
      have hbz_cr := checkTri_blue_crosses lt (by rw [hE]; simp)
        (Finset.mem_inter.mp (hgates ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2 huncov
      have hbx_cr := checkTri_blue_crosses lt (by rw [hE]; simp)
        (Finset.mem_sdiff.mp hbx_f).1 huncov
      have hzx_nc := noncross_of_two_cross c hbz_cr hbx_cr
      simp [hzx_nc, hbz_cr]
  have hzx_in_J : s(z, x) ∈ triEdges J := by
    rcases hJ_cases with rfl | rfl
    · exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hzx⟩
    · exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hzx⟩
  intro hdisj
  apply Finset.disjoint_left.mp hdisj hzx_in_J
  exact mem_firedEdges_iff.mpr ⟨_, List.mem_singleton_self _, hfire, rfl⟩

 theorem privHingeRule_covers [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {q : Finset V} (hpriv : IsPrivateSource lt q)
    {J : Finset V} (hJ : IsCheckTri lt J) (hqJ : q ∈ checkSources lt J) {c : V → Bool}
    (huncov : Disjoint (triEdges J) (firedEdges (initRules G lt.O lt.A (Q lt.O lt.P)) c)) :
    ¬ Disjoint (triEdges J) (firedEdges [privHingeRule lt hpriv] c) := by
  unfold privHingeRule
  let h := one_gate_private_exists (Classical.choose_spec hpriv.2).1 (Classical.choose_spec hpriv.2).2
  rcases Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h.2)))
    with ⟨hab, haz, hbz, hax, hbx, hzx, hq_eq, hbase, hgates, hverts, _, _, hfree, _⟩
  exact privHingeRule_covers_aux lt hpriv hab haz hbz hax hbx hzx hq_eq hbase hgates hverts hfree
    hJ hqJ huncov


 theorem singletonHingeRules_covers [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {q J : Finset V} (hq : q ∈ Q_L_priv lt)
    (hJ : IsCheckTri lt J) (hcs : checkSources lt J = {q}) {c : V → Bool}
    (huncov : Disjoint (triEdges J) (firedEdges (initRules G lt.O lt.A (Q lt.O lt.P)) c)) :
    ¬ Disjoint (triEdges J) (firedEdges (singletonHingeRules lt) c) := by
  obtain ⟨_, a, b, z, x, hab, haz, hbz, hax, _, hzx, hq_eq, hbase, hgates, hverts, hapex,
      hJ_eq, hfree, _, _, _, _, _⟩ := one_gate_private_exists hJ hcs
  have he_hinge : s(z, x) ∈ hingeEdgeSet lt q := by
    rw [hingeEdgeSet_eq_singleton hapex hfree]; simp
  have he_HL : s(z, x) ∈ H_L lt := Finset.mem_biUnion.mpr ⟨q, hq, he_hinge⟩
  let eSub : { e : Sym2 V // e ∈ H_L lt } := ⟨s(z, x), he_HL⟩
  have hr_mem : singletonHingeRuleFor lt eSub ∈ singletonHingeRules lt :=
    List.mem_map.mpr ⟨eSub, Finset.mem_toList.mpr (Finset.mem_attach _ eSub), rfl⟩
  have hq_in_Priv : q ∈ privFilter lt eSub.1 := Finset.mem_filter.mpr ⟨hq, he_hinge⟩
  by_cases h1 : (privFilter lt eSub.1).card = 1
  · have hq_eq_uniq : uniqElem h1 = q := by
      obtain ⟨r, hr⟩ := Finset.card_eq_one.mp h1
      have hrq : q = r := Finset.mem_singleton.mp (hr ▸ hq_in_Priv)
      exact uniqElem_eq h1 (hr.trans (by rw [hrq]))
    have hrule_eq : singletonHingeRuleFor lt eSub =
        privHingeRule lt (Finset.mem_filter.mp (Finset.mem_filter.mp (uniqElem_mem h1)).1).2 := by
      unfold singletonHingeRuleFor
      exact dif_pos h1
    have hq_in_cs : uniqElem h1 ∈ checkSources lt J := by rw [hq_eq_uniq, hcs]; simp
    have hhit := privHingeRule_covers lt
      (Finset.mem_filter.mp (Finset.mem_filter.mp (uniqElem_mem h1)).1).2 hJ hq_in_cs huncov
    rw [Finset.not_disjoint_iff] at hhit ⊢
    obtain ⟨ed, hedJ, hedF⟩ := hhit
    obtain ⟨r, hr, hrf, rfl⟩ := mem_firedEdges_iff.mp hedF
    rw [List.mem_singleton] at hr
    rw [hr] at hedJ hrf
    exact ⟨_, hedJ, mem_firedEdges_iff.mpr ⟨singletonHingeRuleFor lt eSub, hr_mem,
      hrule_eq.symm ▸ hrf, congrArg ColorRule.edge hrule_eq⟩⟩
  · have hrule_eq : singletonHingeRuleFor lt eSub = ⟨s(z, x), fun c' => !isCross c' s(z, x)⟩ := by
      unfold singletonHingeRuleFor
      exact dif_neg h1
    have hx_mem : x ∈ freeApices lt q := by rw [hfree]; simp
    obtain ⟨_, _, _, _, _, _, hax_f, _⟩ := freePage_destruct hq_eq hbase hverts hab hx_mem
    have hE_J : triEdges J = {s(a, z), s(a, x), s(z, x)} := hJ_eq ▸ triEdges_triple haz hax hzx
    have haz_cr := checkTri_blue_crosses lt (hE_J ▸ Finset.mem_insert_self _ _)
      (Finset.mem_inter.mp (hgates ▸ Finset.mem_insert_self _ _)).2 huncov
    have hax_cr := checkTri_blue_crosses lt
      (hE_J ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (Finset.mem_sdiff.mp hax_f).1 huncov
    have hzx_nc := noncross_of_two_cross c haz_cr hax_cr
    intro hdisj
    apply Finset.disjoint_left.mp hdisj (by rw [hE_J]; simp : s(z, x) ∈ triEdges J)
    exact mem_firedEdges_iff.mpr ⟨singletonHingeRuleFor lt eSub, hr_mem,
      by rw [hrule_eq]; simp [hzx_nc], by rw [hrule_eq]⟩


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
    (lt : LexTriple G) {J : Finset V} (hJ : IsCheckTri lt J) {c : V → Bool}
    (huncov : Disjoint (triEdges J) (firedEdges (initRules G lt.O lt.A (Q lt.O lt.P)) c)) :
    ¬ Disjoint (triEdges J) (firedEdges (checkRules lt) c) := by
  classical
  have hspec := greedyGroups_spec lt
  have ⟨hge1, hle2⟩ := hJ.card_checkSources_bounds
  have hlift_group : ∀ (idx : Fin (greedyGroups lt).length),
      ¬ Disjoint (triEdges J) (firedEdges (groupRules lt idx) c) →
      ¬ Disjoint (triEdges J) (firedEdges (checkRules lt) c) := by
    intro idx hhit
    rw [Finset.not_disjoint_iff] at hhit ⊢
    obtain ⟨ed, hedJ, hedF⟩ := hhit
    obtain ⟨r, hr, hrf, rfl⟩ := mem_firedEdges_iff.mp hedF
    refine ⟨r.edge, hedJ, mem_firedEdges_iff.mpr ⟨r, ?_, hrf, rfl⟩⟩
    rw [checkRules, List.mem_append]
    right
    exact List.mem_flatten.mpr ⟨groupRules lt idx,
      List.mem_map.mpr ⟨idx, List.mem_finRange idx, rfl⟩, hr⟩
  have hlift_rule : ∀ (idx : Fin (greedyGroups lt).length) (r : ColorRule V),
      r ∈ groupRules lt idx → ¬ Disjoint (triEdges J) (firedEdges [r] c) →
      ¬ Disjoint (triEdges J) (firedEdges (checkRules lt) c) := by
    intro idx r hr hhit
    apply hlift_group idx
    rw [Finset.not_disjoint_iff] at hhit ⊢
    obtain ⟨ed, hedJ, hedF⟩ := hhit
    obtain ⟨r', hr', hrf, rfl⟩ := mem_firedEdges_iff.mp hedF
    rw [List.mem_singleton] at hr'
    rw [hr'] at hedJ hrf
    exact ⟨r.edge, hedJ, mem_firedEdges_iff.mpr ⟨r, hr, hrf, rfl⟩⟩
  by_cases h1 : (checkSources lt J).card = 1
  · -- One-gate check triangle of a private single source q
    obtain ⟨q, hcs⟩ := Finset.card_eq_one.mp h1
    have hq_single : q ∈ singleSources lt := (one_gate_private_exists hJ hcs).1
    have hqQ : q ∈ lt.Q := singleSources_subset_Q lt hq_single
    have hpriv : IsPrivateSource lt q := ⟨hqQ, J, hJ, hcs⟩
    obtain ⟨i, hi, hqg, _⟩ := exists_unique_group_index lt hq_single
    let idx : Fin (greedyGroups lt).length := ⟨i, hi⟩
    let g := (greedyGroups lt)[i]
    by_cases hg1 : g.sources.card = 1
    · -- Singleton group: q ∈ Q_L_priv lt, covered by singletonHingeRules lt
      have hq_QL : q ∈ Q_L lt := mem_groupUnion_iff.mpr
        ⟨g, List.mem_filter.mpr ⟨List.getElem_mem hi, decide_eq_true hg1⟩, hqg⟩
      have hq_priv : q ∈ Q_L_priv lt := Finset.mem_filter.mpr ⟨hq_QL, hpriv⟩
      have hhit := singletonHingeRules_covers lt hq_priv hJ hcs huncov
      intro hdisj
      exact hhit (hdisj.mono_right (by rw [checkRules, firedEdges_append]; exact Finset.subset_union_left))
    · -- Nonsingleton group: either selected (privHingeRule) or unselected (bothGatesCrossRules)
      by_cases hsel : q ∈ selectedSet g
      · let qSub : { q : Finset V // q ∈ selectedSet (greedyGroups lt)[idx.1] } := ⟨q, hsel⟩
        have hrule_eq : ncOrPrivRuleFor lt idx qSub = privHingeRule lt hpriv := by
          unfold ncOrPrivRuleFor
          simp only [qSub, hpriv, ↓reduceDIte]
        have hr_mem : ncOrPrivRuleFor lt idx qSub ∈ groupRules lt idx := by
          unfold groupRules
          simp only [show ¬ ((greedyGroups lt)[idx.1].sources.card = 1) from hg1, ↓reduceIte,
            List.mem_append]
          left; right
          exact List.mem_map.mpr ⟨qSub, Finset.mem_toList.mpr (Finset.mem_attach _ qSub), rfl⟩
        have hhit := privHingeRule_covers lt hpriv hJ (by rw [hcs]; simp) huncov
        exact hlift_rule idx (ncOrPrivRuleFor lt idx qSub) hr_mem (by rw [hrule_eq]; exact hhit)
      · have hq_unsel : q ∈ unselectedSet g := Finset.mem_sdiff.mpr ⟨hqg, hsel⟩
        have hnd : ¬ Disjoint (triEdges J) (triEdges q) :=
          (Finset.mem_filter.mp (by rw [hcs]; simp : q ∈ checkSources lt J)).2
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨e, heJ, heq⟩ := hnd
        have heGate : e ∈ sourceGates lt.O q :=
          hJ.inter_source_subset_gates hqQ (Finset.mem_inter.mpr ⟨heJ, heq⟩)
        have hcr := checkTri_blue_crosses lt heJ (Finset.mem_inter.mp heGate).2 huncov
        apply hlift_group idx
        intro hdisj
        apply Finset.disjoint_left.mp hdisj heJ
        refine mem_firedEdges_iff.mpr ⟨crossGateRule e, ?_, hcr, rfl⟩
        unfold groupRules
        simp only [show ¬ ((greedyGroups lt)[idx.1].sources.card = 1) from hg1, ↓reduceIte,
          List.mem_append]
        left; left
        exact List.mem_flatten.mpr ⟨bothGatesCrossRules lt q,
          List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq_unsel, rfl⟩,
          List.mem_map.mpr ⟨e, Finset.mem_toList.mpr heGate, rfl⟩⟩
  · -- Two-gate check triangle meeting two distinct single sources q₁, q₂
    have hcard2 : (checkSources lt J).card = 2 := by omega
    obtain ⟨r₁, r₂, hrne, hcs_r⟩ := Finset.card_eq_two.mp hcard2
    have hr1s : r₁ ∈ singleSources lt := checkSources_subset_singleSources hJ (by rw [hcs_r]; simp)
    have hr2s : r₂ ∈ singleSources lt := checkSources_subset_singleSources hJ (by rw [hcs_r]; simp)
    obtain ⟨i1, hi1, hr1g, _⟩ := exists_unique_group_index lt hr1s
    obtain ⟨i2, hi2, hr2g, _⟩ := exists_unique_group_index lt hr2s
    -- Order q₁, q₂ so q₁ has the smaller group index m = min i1 i2 ≤ j2
    have hord : ∃ q₁ q₂ : Finset V, ∃ m j2 : ℕ, ∃ hm : m < (greedyGroups lt).length,
        ∃ hj2 : j2 < (greedyGroups lt).length,
        q₁ ≠ q₂ ∧ checkSources lt J = {q₁, q₂} ∧ m ≤ j2 ∧
        q₁ ∈ (greedyGroups lt)[m].sources ∧ q₂ ∈ (greedyGroups lt)[j2].sources ∧
        2 ≤ (greedyGroups lt)[m].sources.card := by
      have hge2_min := two_gate_not_assigned_to_singleton lt hJ hcs_r hrne hi1 hi2 hr1g hr2g
      by_cases hle : i1 ≤ i2
      · have hmin : min i1 i2 = i1 := min_eq_left hle
        exact ⟨r₁, r₂, i1, i2, hi1, hi2, hrne, hcs_r, hle, hr1g, hr2g, by simpa [hmin] using hge2_min⟩
      · have hle' : i2 ≤ i1 := le_of_not_ge hle
        have hmin : min i1 i2 = i2 := min_eq_right hle'
        exact ⟨r₂, r₁, i2, i1, hi2, hi1, hrne.symm, hcs_r.trans (Finset.pair_comm r₁ r₂), hle',
          hr2g, hr1g, by simpa [hmin] using hge2_min⟩
    obtain ⟨q₁, q₂, m, j2, hm, hj2, hqne, hcs, hmj2, hq1g, hq2g, hge2⟩ := hord
    let idx : Fin (greedyGroups lt).length := ⟨m, hm⟩
    let g := (greedyGroups lt)[m]
    have hg_mem : g ∈ greedyGroups lt := List.getElem_mem hm
    have hnot1 : ¬ (g.sources.card = 1) := by dsimp only [g]; omega
    have hq1s : q₁ ∈ singleSources lt := hspec.union_eq ▸ mem_groupUnion_iff.mpr ⟨g, hg_mem, hq1g⟩
    have hq1Q : q₁ ∈ lt.Q := singleSources_subset_Q lt hq1s
    have hq2s : q₂ ∈ singleSources lt :=
      hspec.union_eq ▸ mem_groupUnion_iff.mpr ⟨_, List.getElem_mem hj2, hq2g⟩
    have hq2Q : q₂ ∈ lt.Q := singleSources_subset_Q lt hq2s
    have hq1_np : ¬ IsPrivateSource lt q₁ := by
      rintro ⟨_, J1, hJ1, hcs1⟩
      exact private_two_gate_exclusive hJ1 hcs1 hJ (by rw [hcs]; simp) hcard2
    -- Helper: if any source q ∈ unselectedSet g meets J, unselRules covers J
    have hunsel_cover : ∀ q ∈ unselectedSet g, q ∈ checkSources lt J →
        ¬ Disjoint (triEdges J) (firedEdges (checkRules lt) c) := by
      intro q hqu hqcs
      have hqQ := checkSources_subset_Q lt J hqcs
      have hnd := (Finset.mem_filter.mp hqcs).2
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨e, heJ, heq⟩ := hnd
      have heGate := hJ.inter_source_subset_gates hqQ (Finset.mem_inter.mpr ⟨heJ, heq⟩)
      have hcr := checkTri_blue_crosses lt heJ (Finset.mem_inter.mp heGate).2 huncov
      apply hlift_group idx
      intro hdisj
      apply Finset.disjoint_left.mp hdisj heJ
      refine mem_firedEdges_iff.mpr ⟨crossGateRule e, ?_, hcr, rfl⟩
      unfold groupRules
      simp only [show ¬ ((greedyGroups lt)[idx.1].sources.card = 1) from hnot1, ↓reduceIte,
        List.mem_append]
      left; left
      exact List.mem_flatten.mpr ⟨bothGatesCrossRules lt q,
        List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hqu, rfl⟩,
        List.mem_map.mpr ⟨e, Finset.mem_toList.mpr heGate, rfl⟩⟩
    -- If q₁ is unselected, done immediately
    by_cases hq1_sel : q₁ ∈ selectedSet g
    · have hc1 : g.center ∈ singleSides lt q₁ := hspec.center_mem_each g hg_mem q₁ hq1g
      have hcards1 := central_noncentral_cards hq1s hc1
      -- q₂ lies in rem = groupUnion ((greedyGroups lt).drop m)
      have hq2_rem : q₂ ∈ groupUnion ((greedyGroups lt).drop m) := by
        apply mem_groupUnion_iff.mpr
        refine ⟨(greedyGroups lt)[j2], ?_, hq2g⟩
        have hidx_d : j2 - m < ((greedyGroups lt).drop m).length := by simp; omega
        have hget_d : ((greedyGroups lt).drop m)[j2 - m]'hidx_d = (greedyGroups lt)[j2] := by
          simp [Nat.add_sub_of_le hmj2]
        rw [← hget_d]
        exact List.getElem_mem hidx_d
      -- J hits sourceGates lt.O q₁ = centralGateSet ∪ noncentralGateSet
      have hJ_hit_q1 : ¬ Disjoint (triEdges J) (centralGateSet lt g.center q₁) ∨
          ¬ Disjoint (triEdges J) (noncentralGateSet lt g.center q₁) := by
        have hnd := (Finset.mem_filter.mp (by rw [hcs]; simp : q₁ ∈ checkSources lt J)).2
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨e, heJ, heq⟩ := hnd
        have heGate := hJ.inter_source_subset_gates hq1Q (Finset.mem_inter.mpr ⟨heJ, heq⟩)
        rw [← centralGateSet_union_noncentralGateSet hq1s hc1, Finset.mem_union] at heGate
        rcases heGate with hcg | hncg
        · exact Or.inl (fun hd => Finset.disjoint_left.mp hd heJ hcg)
        · exact Or.inr (fun hd => Finset.disjoint_left.mp hd heJ hncg)
      rcases hJ_hit_q1 with hcent | hnoncent
      · -- Central contact: q₂ MUST also lie in g.sources (since g.center ∈ singleSides lt q₂)!
        obtain ⟨a1, b1, z1, x1, hab1, haz1, hbz1, hax1, hbx1, _, hq1_eq, hq1_base, _,
            hq1_verts, hq1_apex, hq1_free, _, hq1_sides, hce1, _⟩ :=
          single_source_group_destruct hq1s hc1
        obtain ⟨_, _, hcg1, _, _⟩ :=
          central_noncentral_sets_eq hab1 hax1 hbx1 hq1_verts hq1_apex hq1_sides
        rw [← hce1] at hcg1
        have hgate1_J : s(a1, z1) ∈ triEdges J := by
          rw [Finset.not_disjoint_iff] at hcent
          obtain ⟨ed, hedJ, hedG⟩ := hcent
          rw [hcg1, Finset.mem_singleton] at hedG
          exact hedG ▸ hedJ
        obtain ⟨_, _, _, _, _, _, hcenter_q2, _, _, _⟩ :=
          two_gate_contact_of_gate_mem hJ hcs hqne hab1 haz1 hbz1 hq1_eq hq1_base hq1_verts
            hq1_apex hq1_free hgate1_J
        have hq2_in_g : q₂ ∈ g.sources := by
          rw [(hspec.step_spec m hm).1]
          exact Finset.mem_filter.mpr ⟨hq2_rem, hce1 ▸ hcenter_q2⟩
        by_cases hq2_sel : q₂ ∈ selectedSet g
        · obtain ⟨w, u1, u2, _, _, _, _, hwu1, hwu2, hu12, hJ_eq, _, hcg2, _, _⟩ :=
            centralAdj_geom hg_mem hq1g hq2_in_g hqne hJ hcs hcent
          have hh2 : ¬ Disjoint (triEdges J) (centralGateSet lt g.center q₂) := by
            intro hd
            have hwu2_J : s(w, u2) ∈ triEdges J := by
              rw [hJ_eq]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hwu2⟩
            apply Finset.disjoint_left.mp hd hwu2_J
            rw [hcg2]; simp
          have hhit := centralGroupRules_covers lt hg_mem hge2 hq1_sel hq2_sel hqne hJ hcs
            hcent hh2 huncov
          apply hlift_group idx
          intro hdisj
          apply hhit (hdisj.mono_right _)
          unfold groupRules
          simp only [show ¬ ((greedyGroups lt)[idx.1].sources.card = 1) from hnot1, ↓reduceIte,
            firedEdges_append]
          exact Finset.subset_union_right
        · exact hunsel_cover q₂ (Finset.mem_sdiff.mpr ⟨hq2_in_g, hq2_sel⟩) (by rw [hcs]; simp)
      · -- Noncentral contact: covered by ncOrPrivRuleFor lt idx ⟨q₁, hq1_sel⟩!
        let qSub : { q : Finset V // q ∈ selectedSet (greedyGroups lt)[idx.1] } := ⟨q₁, hq1_sel⟩
        have hr_mem : ncOrPrivRuleFor lt idx qSub ∈ groupRules lt idx := by
          unfold groupRules
          simp only [show ¬ ((greedyGroups lt)[idx.1].sources.card = 1) from hnot1, ↓reduceIte,
            List.mem_append]
          left; right
          exact List.mem_map.mpr ⟨qSub, Finset.mem_toList.mpr (Finset.mem_attach _ qSub), rfl⟩
        obtain ⟨a1, b1, z1, x1, hab1, haz1, hbz1, hax1, hbx1, _, hq1_eq, hq1_base, hq1_gates,
            hq1_verts, hq1_apex, hq1_free, _, hq1_sides, hce1, _⟩ :=
          single_source_group_destruct hq1s hc1
        obtain ⟨_, hnct1, _, hncg1, hncs1⟩ :=
          central_noncentral_sets_eq hab1 hax1 hbx1 hq1_verts hq1_apex hq1_sides
        rw [← hce1] at hnct1 hncg1 hncs1
        have hbz1_J : s(b1, z1) ∈ triEdges J := by
          rw [Finset.not_disjoint_iff] at hnoncent
          obtain ⟨ed, hedJ, hedG⟩ := hnoncent
          rw [hncg1, Finset.mem_singleton] at hedG
          exact hedG ▸ hedJ
        have hbz1_blue : s(b1, z1) ∈ packEdges lt.O :=
          (Finset.mem_inter.mp (hq1_gates ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
        have hbz1_cr : isCross c s(b1, z1) = true :=
          checkTri_blue_crosses lt hbz1_J hbz1_blue huncov
        apply hlift_rule idx (ncOrPrivRuleFor lt idx qSub) hr_mem
        by_cases hge4 : 4 ≤ g.sources.card
        · have hge4' : 4 ≤ (greedyGroups lt)[idx.1].sources.card := hge4
          have hncg_u : uniqElem hcards1.2.2.2.1 = s(b1, z1) := uniqElem_eq hcards1.2.2.2.1 hncg1
          have hrule_eq : ncOrPrivRuleFor lt idx qSub = crossGateRule s(b1, z1) := by
            unfold ncOrPrivRuleFor
            rw [dif_neg hq1_np]
            simp only [hge4', ↓reduceIte, hncg_u]
          intro hdisj
          apply Finset.disjoint_left.mp hdisj hbz1_J
          rw [hrule_eq]
          exact mem_firedEdges_iff.mpr ⟨crossGateRule s(b1, z1), List.mem_singleton_self _, hbz1_cr, rfl⟩
        · have hge4' : ¬ (4 ≤ (greedyGroups lt)[idx.1].sources.card) := hge4
          obtain ⟨v, hq2_apex, hbv, hzv, hJ_eq, hbv_gate, hbx_q2, _, _, _⟩ :=
            two_gate_contact_of_gate_mem hJ hcs hqne hab1.symm hbz1 haz1
              (hq1_eq.trans (Finset.insert_comm a1 b1 {z1})) (by rw [hq1_base, Sym2.eq_swap])
              (hq1_verts.trans (Finset.pair_comm a1 b1)) hq1_apex hq1_free hbz1_J
          have hb_u : uniqElem hcards1.2.1 = b1 := uniqElem_eq hcards1.2.1 hnct1
          have hz_u : uniqElem hcards1.2.2.2.2.2 = z1 := uniqElem_eq hcards1.2.2.2.2.2 hq1_apex
          have henc_u : uniqElem hcards1.2.2.2.2.1 = s(b1, x1) := uniqElem_eq hcards1.2.2.2.2.1 hncs1
          have hv_in_S : v ∈ noncentralPartnerHeads lt idx q₁ hq1g := by
            unfold noncentralPartnerHeads
            refine Finset.mem_biUnion.mpr ⟨q₂, ?_, by rw [hq2_apex]; simp⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hqne.symm,
              Finset.mem_filter.mpr ⟨hq2_rem, henc_u.symm ▸ hbx_q2⟩⟩,
              J, mem_triFinset_iff.mpr (isNClique_deleteEdges_iff.mp hJ.1).1, hJ, hcs, hnoncent⟩
          have hbv_J : s(b1, v) ∈ triEdges J := by
            rw [hJ_eq]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hbv⟩
          have hbv_cr : isCross c s(b1, v) = true :=
            checkTri_blue_crosses lt hbv_J (Finset.mem_inter.mp hbv_gate).2 huncov
          have hrule_eq : ncOrPrivRuleFor lt idx qSub =
              gatePartnersRule b1 z1 (noncentralPartnerHeads lt idx q₁ hq1g) := by
            unfold ncOrPrivRuleFor
            rw [dif_neg hq1_np]
            simp only [hge4', ↓reduceIte, hb_u, hz_u]
            rfl
          intro hdisj
          apply Finset.disjoint_left.mp hdisj hbz1_J
          rw [hrule_eq]
          refine mem_firedEdges_iff.mpr ⟨gatePartnersRule b1 z1 _, List.mem_singleton_self _, ?_, rfl⟩
          unfold gatePartnersRule
          dsimp only
          rw [decide_eq_true_eq]
          exact ⟨(isCross_mk_eq_true c b1 z1).mp hbz1_cr, v, hv_in_S,
            (isCross_mk_eq_true c b1 v).mp hbv_cr⟩
    · exact hunsel_cover q₁ (Finset.mem_sdiff.mpr ⟨hq1g, hq1_sel⟩) (by rw [hcs]; simp)
