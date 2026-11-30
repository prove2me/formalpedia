-- Prove2me | solution 1 for SensitivityActiveSocketPopulation.actual_conflict_edge_bound
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:08:45.063444+00:00
-- url     : https://prove2.me/submissions/949623cf-f520-4554-aaff-1e2ea0288570

import Definitions.hex_ec.hex_d5.Def_Sensitivity214439_PairedSemantic_Solutions_ActiveSocketPopulation
import Definitions.hex_ad.hex_ed.Def_Sensitivity214439_PairedSemantic_Solutions_GraphPopulationBounds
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
namespace SensitivityActiveSocketPopulation
end SensitivityActiveSocketPopulation
namespace SensitivityGraphPopulation
end SensitivityGraphPopulation
namespace SensitivityHighHeadGuardBridge
end SensitivityHighHeadGuardBridge
namespace SensitivityPseudoforest
end SensitivityPseudoforest
namespace SensitivityRankedConstruction
end SensitivityRankedConstruction


/-! Population inequalities with actual positive-socket and guard-count premises. -/
open SensitivityActiveSocketPopulation
open scoped Classical BigOperators
open SensitivityRankedConstruction SensitivityHighHeadGuardBridge
open SensitivityActiveSocketGeometry SensitivityGraphPopulation SensitivityPseudoforest
set_option autoImplicit false
variable {V M B I Color : Type} {L : ℕ}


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

theorem _root_.solution [Fintype M] [Fintype B]
    (row : RowFamily I Color L) (macroArc : M → M → Prop)
    (label : M → M → Bool) (internalArc : B → B → Prop)
    (hinternal : CoversPairs internalArc) (active : M × B → Bool)
    (s : Finset (M × B)) (cutoff : ℕ)
    (x : (((M × B) × Bool) × I) → Bool)
    (hactive : ∀ v ∈ s, passes row cutoff (socketInput x (v, active v))) :
    edgeCount (candidateGraph macroArc label active s) ≤
      ∑ v ∈ s, guardCount row (pairedTournamentGuards macroArc label internalArc) v cutoff x  := by
  classical
  set S : Finset (Σ _ : s, M × B) := (Finset.univ : Finset s).sigma
    (fun v => s.filter (DirectedConflict macroArc label internalArc active v.1)) with hS
  have hsum : ∑ v ∈ s, guardCount row (pairedTournamentGuards macroArc label internalArc) v cutoff x
      = ∑ v : s, guardCount row (pairedTournamentGuards macroArc label internalArc) v.1 cutoff x :=
    (Finset.sum_coe_sort s _).symm
  have h1 : S.card ≤ ∑ v ∈ s, guardCount row (pairedTournamentGuards macroArc label internalArc) v cutoff x := by
    rw [hsum, hS, Finset.card_sigma]
    exact Finset.sum_le_sum (fun v _ => dcle row macroArc label internalArc active s cutoff x hactive v.1)
  refine le_trans ?_ h1
  unfold edgeCount
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  let f : (Σ _ : s, M × B) → Sym2 s := fun p => if h : p.2 ∈ s then s(p.1, ⟨p.2, h⟩) else s(p.1, p.1)
  refine le_trans (Finset.card_le_card (t := S.image f) ?_) Finset.card_image_le
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    have hc : Conflict macroArc label active a.1 b.1 := he
    rw [Finset.mem_image]
    rcases chd hinternal active hc with h | h
    · refine ⟨⟨a, b.1⟩, ?_, ?_⟩
      · rw [hS, Finset.mem_sigma]; exact ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨b.2, h⟩⟩
      · simp only [f, dif_pos b.2, Subtype.coe_eta]
    · refine ⟨⟨b, a.1⟩, ?_, ?_⟩
      · rw [hS, Finset.mem_sigma]; exact ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨a.2, h⟩⟩
      · simp only [f, dif_pos a.2, Subtype.coe_eta]
        exact Sym2.eq_swap


