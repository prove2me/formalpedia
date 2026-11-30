-- Prove2me | solution 1 for SensitivityZeroPrefixMarkers.simultaneous_markers_bound
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:10:51.624343+00:00
-- url     : https://prove2.me/submissions/5c0c93b9-cd14-4bfb-ba1c-93b60b4395d0

import Definitions.hex_02.hex_28.Def_Sensitivity214439_PairedSemantic_Solutions_ActiveSocketMacroGeometry
import Definitions.hex_4c.hex_49.Def_Sensitivity214439_PairedSemantic_Solutions_HighHeadGuardBridge
import Definitions.hex_9e.hex_af.Def_Sensitivity214439_PairedSemantic_Solutions_MarkedSocketPopulation
import Definitions.hex_17.hex_9d.Def_Sensitivity214439_PairedSemantic_Solutions_TournamentSocketGuards
import Definitions.hex_e5.hex_d8.Def_Sensitivity214439_Phase0_Solutions_RankedBooleanConstruction
import Definitions.hex_85.hex_85.Def_Sensitivity214439_Phase0_Solutions_SocketGateConstruction
import Definitions.hex_6e.hex_12.Def_Sensitivity214439_Phase0_Solutions_TournamentGuardCoverage
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Fin
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

namespace SensitivityActiveSocketGeometry
end SensitivityActiveSocketGeometry
namespace SensitivityHighHeadGuardBridge
end SensitivityHighHeadGuardBridge
namespace SensitivityMarkedSocketPopulation
end SensitivityMarkedSocketPopulation
namespace SensitivityRankedConstruction
end SensitivityRankedConstruction
namespace SensitivityZeroPrefixMarkers
end SensitivityZeroPrefixMarkers


/-! Simultaneous perfect markers bound the actual zero-failure prefix. -/
open SensitivityZeroPrefixMarkers
open scoped Classical BigOperators
open SensitivityRankedConstruction SensitivityHighHeadGuardBridge
open SensitivityActiveSocketGeometry SensitivityMarkedSocketPopulation
set_option autoImplicit false
variable {M B I Color : Type} {L : ℕ}


theorem chd {M B : Type} {macroArc : M → M → Prop} {label : M → M → Bool} {internalArc : B → B → Prop}
    (hinternal : CoversPairs internalArc) (active : M × B → Bool)
    {v w : M × B} (h : Conflict macroArc label active v w) :
    DirectedConflict macroArc label internalArc active v w ∨
      DirectedConflict macroArc label internalArc active w v := by
  obtain ⟨hne, h⟩ := h
  by_cases hm : v.1 = w.1
  · have h2 : v.2 ≠ w.2 := fun e => hne (Prod.ext hm e)
    rcases hinternal v.2 w.2 h2 with a | a
    · left
      refine ⟨Or.inr ⟨hm.symm, h2.symm, a⟩, ?_⟩
      unfold pairedCheck
      rw [if_pos hm.symm]
      cases active w <;> simp
    · right
      refine ⟨Or.inr ⟨hm, h2, a⟩, ?_⟩
      unfold pairedCheck
      rw [if_pos hm]
      cases active v <;> simp
  rcases h with h | ⟨a, e⟩ | ⟨a, e⟩
  · exact absurd h hm
  · left
    refine ⟨Or.inl ⟨Ne.symm hm, a⟩, ?_⟩
    unfold pairedCheck
    rw [if_neg (Ne.symm hm), e]; simp
  · right
    refine ⟨Or.inl ⟨hm, a⟩, ?_⟩
    unfold pairedCheck
    rw [if_neg hm, e]; simp

theorem dcle {M B I Color : Type} {L : ℕ} [Fintype M] [Fintype B]
    (row : RowFamily I Color L) (macroArc : M → M → Prop)
    (label : M → M → Bool) (internalArc : B → B → Prop) (active : M × B → Bool)
    (s : Finset (M × B)) (cutoff : ℕ) (x : (((M × B) × Bool) × I) → Bool)
    (hactive : ∀ v ∈ s, passes row cutoff (socketInput x (v, active v))) (v : M × B) :
    (s.filter (DirectedConflict macroArc label internalArc active v)).card ≤
      guardCount row (pairedTournamentGuards macroArc label internalArc) v cutoff x := by
  classical
  unfold guardCount
  have hmem : ∀ w : M × B, ∀ q ∈ pairedCheck label v w, q.1 = w := by
    intro w q hq
    unfold pairedCheck at hq
    split_ifs at hq
    · rcases Finset.mem_insert.1 hq with h | h
      · rw [h]
      · rw [Finset.mem_singleton.1 h]
    · rw [Finset.mem_singleton.1 hq]
  apply Finset.card_le_card_of_injOn (pairedCheck label v)
  · intro w hw
    rw [Finset.mem_coe, Finset.mem_filter] at hw
    obtain ⟨hws, harc, hin⟩ := hw
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨?_, (w, active w), hin, hactive w hws⟩
    unfold pairedTournamentGuards
    rw [Finset.mem_union]
    unfold pairedCheck
    rcases harc with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · left
      rw [if_neg h1]
      exact Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
    · right
      rw [if_pos h1]
      exact Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2, h3⟩, rfl⟩
  · intro a ha b _ heq
    rw [Finset.mem_coe, Finset.mem_filter] at ha
    have h1 := ha.2.2
    rw [heq] at h1
    exact hmem b _ h1

theorem dcirr {M B : Type} (macroArc : M → M → Prop) (label : M → M → Bool) (internalArc : B → B → Prop)
    (active : M × B → Bool) (v : M × B) : ¬ DirectedConflict macroArc label internalArc active v v := by
  rintro ⟨h | h, _⟩
  · exact h.1 rfl
  · exact h.2.1 rfl

theorem lmb {M B I Color : Type} {L : ℕ} [Fintype M] [Fintype B]
    (row : RowFamily I Color L) (macroArc : M → M → Prop)
    (label : M → M → Bool) (internalArc : B → B → Prop)
    (active : M × B → Bool) (candidates markers : Finset (M × B))
    (hdisj : Disjoint candidates markers) (cutoff : ℕ)
    (x : (((M × B) × Bool) × I) → Bool)
    (hactive : ∀ w ∈ candidates, passes row cutoff (socketInput x (w, active w)))
    (hhigh : ∀ w ∈ markers, ∀ b, passes row cutoff (socketInput x (w, b))) (v : M × B) :
    (candidates.filter (DirectedConflict macroArc label internalArc active v)).card +
      (markers.filter (pairedArc macroArc internalArc v)).card ≤
      guardCount row (pairedTournamentGuards macroArc label internalArc) v cutoff x := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  unfold guardCount
  have hmem : ∀ w : M × B, ∀ q ∈ pairedCheck label v w, q.1 = w := by
    intro w q hq
    unfold pairedCheck at hq
    split_ifs at hq
    · rcases Finset.mem_insert.1 hq with h | h
      · rw [h]
      · rw [Finset.mem_singleton.1 h]
    · rw [Finset.mem_singleton.1 hq]
  have hne : ∀ w : M × B, ∃ q, q ∈ pairedCheck label v w := by
    intro w
    unfold pairedCheck
    split_ifs
    · exact ⟨_, Finset.mem_insert_self _ _⟩
    · exact ⟨_, Finset.mem_singleton_self _⟩
  have hguard : ∀ w, pairedArc macroArc internalArc v w →
      pairedCheck label v w ∈ pairedTournamentGuards macroArc label internalArc v := by
    intro w harc
    unfold pairedTournamentGuards
    rw [Finset.mem_union]
    unfold pairedCheck
    rcases harc with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · left
      rw [if_neg h1]
      exact Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
    · right
      rw [if_pos h1]
      exact Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2, h3⟩, rfl⟩
  have hprop : ∀ w ∈ candidates.filter (DirectedConflict macroArc label internalArc active v) ∪
      markers.filter (pairedArc macroArc internalArc v),
      pairedArc macroArc internalArc v w ∧ guardActive row cutoff x (pairedCheck label v w) := by
    intro w hw
    rcases Finset.mem_union.1 hw with hw | hw
    · rw [Finset.mem_filter] at hw
      exact ⟨hw.2.1, (w, active w), hw.2.2, hactive w hw.1⟩
    · rw [Finset.mem_filter] at hw
      obtain ⟨⟨a, b⟩, hq⟩ := hne w
      have h1 : a = w := hmem w _ hq
      refine ⟨hw.2, (a, b), hq, ?_⟩
      rw [h1]
      exact hhigh w hw.1 b
  apply Finset.card_le_card_of_injOn (pairedCheck label v)
  · intro w hw
    rw [Finset.mem_coe] at hw
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨hguard w (hprop w hw).1, (hprop w hw).2⟩
  · intro a _ b _ heq
    obtain ⟨q, hq⟩ := hne a
    have h1 := hmem a q hq
    rw [heq] at hq
    exact h1.symm.trans (hmem b q hq)

theorem cleandom {M B I Color : Type} {L : ℕ}
    (row : RowFamily I Color L) (macroArc : M → M → Prop)
    (label : M → M → Bool) (internalArc : B → B → Prop)
    (active : M × B → Bool) (candidates : Finset (M × B)) (cutoff : ℕ)
    (x : (((M × B) × Bool) × I) → Bool)
    (hactive : ∀ v ∈ candidates, passes row cutoff (socketInput x (v, active v)))
    (marker v : M × B) (hvc : v ∈ candidates)
    (harc : pairedArc macroArc internalArc marker v)
    (hna : ¬ guardActive row cutoff x (pairedCheck label marker v)) :
    CleanlyDominates macroArc label active marker.1 v := by
  rcases harc with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · refine ⟨h2, fun e => hna ⟨(v, active v), ?_, hactive v hvc⟩⟩
    unfold pairedCheck
    rw [if_neg h1, e]; simp
  · refine absurd ⟨(v, active v), ?_, hactive v hvc⟩ hna
    unfold pairedCheck
    rw [if_pos h1]
    cases active v <;> simp

theorem _root_.solution [Fintype M] [Fintype B]
    (row : RowFamily I Color L) (macroArc : M → M → Prop)
    (label : M → M → Bool) (internalArc : B → B → Prop)
    (hinternal : CoversPairs internalArc) (hcovers : CoversPairs (pairedArc macroArc internalArc))
    (active : M × B → Bool) (candidates markers : Finset (M × B))
    (hdisj : Disjoint candidates markers) (cutoff beta : ℕ)
    (x : (((M × B) × Bool) × I) → Bool)
    (hactive : ∀ v ∈ candidates, passes row cutoff (socketInput x (v, active v)))
    (hhigh : ∀ v ∈ markers, ∀ b, passes row cutoff (socketInput x (v, b)))
    (hzero : ∀ v ∈ candidates,
      guardCount row (pairedTournamentGuards macroArc label internalArc) v cutoff x = 0)
    (hcap : ∀ t ⊆ candidates, Independent macroArc label active t →
      (∀ v ∈ t, ∀ marker ∈ markers,
        CleanlyDominates macroArc label active marker.1 v) → t.card ≤ beta) :
    candidates.card ≤ beta + ∑ marker ∈ markers,
      (failedIntoCandidates row macroArc label internalArc candidates cutoff x marker).card  := by
  classical
  have hind : ∀ t ⊆ candidates, Independent macroArc label active t := by
    intro t ht v hv w hw hc
    have key : ∀ a ∈ candidates, ∀ b ∈ candidates, ¬ DirectedConflict macroArc label internalArc active a b := by
      intro a ha b hb h
      have h1 := dcle row macroArc label internalArc active candidates cutoff x hactive a
      rw [hzero a ha] at h1
      have : 0 < (candidates.filter (DirectedConflict macroArc label internalArc active a)).card :=
        Finset.card_pos.2 ⟨b, Finset.mem_filter.2 ⟨hb, h⟩⟩
      omega
    rcases chd hinternal active hc with h | h
    · exact key v (ht hv) w (ht hw) h
    · exact key w (ht hw) v (ht hv) h
  set bad := markers.biUnion (fun marker => failedIntoCandidates row macroArc label internalArc candidates cutoff x marker) with hbad
  have ht : (candidates \ bad).card ≤ beta := by
    refine hcap _ Finset.sdiff_subset (hind _ Finset.sdiff_subset) (fun v hv marker hmk => ?_)
    rw [Finset.mem_sdiff] at hv
    have hne : marker ≠ v := fun e => Finset.disjoint_left.1 hdisj hv.1 (e ▸ hmk)
    have harc : pairedArc macroArc internalArc marker v := by
      rcases hcovers marker v hne with h | h
      · exact h
      · have h1 := lmb row macroArc label internalArc active candidates markers hdisj cutoff x hactive hhigh v
        rw [hzero v hv.1] at h1
        have : 0 < (markers.filter (pairedArc macroArc internalArc v)).card :=
          Finset.card_pos.2 ⟨marker, Finset.mem_filter.2 ⟨hmk, h⟩⟩
        omega
    refine cleandom row macroArc label internalArc active candidates cutoff x hactive marker v hv.1 harc (fun ha => hv.2 ?_)
    rw [hbad, Finset.mem_biUnion]
    refine ⟨marker, hmk, ?_⟩
    unfold failedIntoCandidates
    exact Finset.mem_filter.2 ⟨hv.1, harc, ha⟩
  have h1 : bad.card ≤ ∑ marker ∈ markers, (failedIntoCandidates row macroArc label internalArc candidates cutoff x marker).card :=
    Finset.card_biUnion_le
  have h2 := Finset.card_le_card_sdiff_add_card (s := candidates) (t := bad)
  omega


