-- Prove2me | solution 1 for SensitivityMarkedPopulationConstraints.actual_marker_forest
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:12:07.4894+00:00
-- url     : https://prove2.me/submissions/d3638dda-b3fb-4c7d-b9a2-b17035a602af

import Definitions.hex_02.hex_28.Def_Sensitivity214439_PairedSemantic_Solutions_ActiveSocketMacroGeometry
import Definitions.hex_4c.hex_49.Def_Sensitivity214439_PairedSemantic_Solutions_HighHeadGuardBridge
import Definitions.hex_9e.hex_af.Def_Sensitivity214439_PairedSemantic_Solutions_MarkedSocketPopulation
import Definitions.hex_b7.hex_8c.Def_Sensitivity214439_PairedSemantic_Solutions_PairedPopulationConstraints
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
import Mathlib.Data.Nat.Choose.Basic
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
namespace SensitivityHighHeadGuardBridge
end SensitivityHighHeadGuardBridge
namespace SensitivityMarkedPopulationConstraints
end SensitivityMarkedPopulationConstraints
namespace SensitivityMarkedPseudoforestPopulation
end SensitivityMarkedPseudoforestPopulation
namespace SensitivityMarkedSocketPopulation
end SensitivityMarkedSocketPopulation
namespace SensitivityPairedPopulation
end SensitivityPairedPopulation
namespace SensitivityRankedConstruction
end SensitivityRankedConstruction


/-! The explicit marked quadratic and pseudoforest inequalities used by the
finite paired-population checker, derived from actual guard incidences. -/
open SensitivityMarkedPopulationConstraints
open scoped Classical BigOperators
open SensitivityRankedConstruction SensitivityHighHeadGuardBridge
open SensitivityActiveSocketGeometry SensitivityActiveSocketPopulation
open SensitivityMarkedSocketPopulation SensitivityMarkedPseudoforestPopulation
open SensitivityPairedPopulation
set_option autoImplicit false
variable {M B I Color : Type} {L : ℕ} [Fintype M] [Fintype B]


noncomputable section
open scoped Classical
variable {V : Type}
def outgoing (R : V → V → Prop) (s : Finset V) (v : V) : Finset V := s.filter (R v)
def incoming (R : V → V → Prop) (s : Finset V) (v : V) : Finset V := s.filter (fun w => R w v)
def neighbors (R : V → V → Prop) (s : Finset V) (v : V) : Finset V :=
  s.filter (fun w => R v w ∨ R w v)
def IsSink (R : V → V → Prop) (s : Finset V) (v : V) : Prop := ∀ w ∈ s, ¬ R v w

structure WeightedCover (R : V → V → Prop) (s : Finset V) where
  colors : V → Finset (Fin 3)
  size : ∀ v ∈ s, (colors v).card = if IsSink R s v then 2 else 1
  proper : ∀ v ∈ s, ∀ w ∈ s, R v w → Disjoint (colors v) (colors w)













theorem sink_erase_source {R : V → V → Prop} {s : Finset V} {v : V}
    (hsource : ∀ w ∈ s, ¬ R w v) {w : V} (hw : w ∈ s) :
    IsSink R (s.erase v) w ↔ IsSink R s w := by
  constructor
  · intro h a ha hra
    by_cases hav : a = v
    · exact hsource w hw (hav ▸ hra)
    · exact h a (Finset.mem_erase.mpr ⟨hav, ha⟩) hra
  · intro h a ha
    exact h a (Finset.mem_of_mem_erase ha)

def extend_source_cover {R : V → V → Prop} {s : Finset V} {v : V}
    (hv : v ∈ s) (hsource : ∀ w ∈ s, ¬ R w v)
    (cover : WeightedCover R (s.erase v)) (palette : Finset (Fin 3))
    (hsize : palette.card = if IsSink R s v then 2 else 1)
    (hproper : ∀ w ∈ s.erase v, R v w → Disjoint palette (cover.colors w)) :
    WeightedCover R s where
  colors := Function.update cover.colors v palette
  size := by
    intro w hw
    by_cases hwv : w = v
    · subst w
      rw [Function.update_self]
      exact hsize
    · rw [Function.update_of_ne hwv,
        cover.size w (Finset.mem_erase.mpr ⟨hwv, hw⟩), sink_erase_source hsource hw]
  proper := by
    intro a ha b hb hab
    have hbne : b ≠ v := by intro h; exact hsource a ha (h ▸ hab)
    by_cases haeq : a = v
    · subst a
      rw [Function.update_self, Function.update_of_ne hbne]
      exact hproper b (Finset.mem_erase.mpr ⟨hbne, hb⟩) hab
    · rw [Function.update_of_ne haeq, Function.update_of_ne hbne]
      exact cover.proper a (Finset.mem_erase.mpr ⟨haeq, ha⟩)
        b (Finset.mem_erase.mpr ⟨hbne, hb⟩) hab








end

theorem cover_exists {V : Type} (R : V → V → Prop) (hirr : ∀ v, ¬ R v v) (n : ℕ) :
    ∀ s : Finset V, s.card = n → (∀ v ∈ s, (outgoing R s v).card ≤ 1) → Nonempty (WeightedCover R s) := by
  induction n with
  | zero =>
    intro s hs _
    rw [Finset.card_eq_zero] at hs; subst hs
    exact ⟨⟨fun _ => ∅, by simp, by simp⟩⟩
  | succ n ih =>
    intro s hs hout
    have hout' : ∀ v : V, ∀ u ∈ s.erase v, (outgoing R (s.erase v) u).card ≤ 1 := by
      intro v u hu
      refine le_trans (Finset.card_le_card ?_) (hout u (Finset.mem_of_mem_erase hu))
      exact Finset.filter_subset_filter _ (Finset.erase_subset _ _)
    have huniq : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, R a b → R a c → b = c := by
      intro a ha b hb c hc h1 h2
      exact Finset.card_le_one.1 (hout a ha) b (Finset.mem_filter.2 ⟨hb, h1⟩) c (Finset.mem_filter.2 ⟨hc, h2⟩)
    have hrec : ∀ v ∈ s, Nonempty (WeightedCover R (s.erase v)) := by
      intro v hv
      exact ih _ (by rw [Finset.card_erase_of_mem hv]; omega) (hout' v)
    by_cases hsrc : ∃ v ∈ s, ∀ w ∈ s, ¬ R w v
    · obtain ⟨v, hv, hsource⟩ := hsrc
      obtain ⟨cover⟩ := hrec v hv
      have : ∃ palette : Finset (Fin 3), palette.card = (if IsSink R s v then 2 else 1) ∧
          ∀ w ∈ s.erase v, R v w → Disjoint palette (cover.colors w) := by
        by_cases hsk : IsSink R s v
        · refine ⟨{0,1}, by rw [if_pos hsk]; rfl, fun w hw h => absurd h (hsk w (Finset.mem_of_mem_erase hw))⟩
        · rw [if_neg hsk]
          unfold IsSink at hsk
          push Not at hsk
          obtain ⟨w, hw, hvw⟩ := hsk
          have hwv : w ≠ v := fun e => hirr v (e ▸ hvw)
          have hwe : w ∈ s.erase v := Finset.mem_erase.2 ⟨hwv, hw⟩
          have h2 : (cover.colors w).card ≤ 2 := by
            rw [cover.size w hwe]; split_ifs <;> omega
          have : ∃ c : Fin 3, c ∉ cover.colors w := by
            by_contra hc
            push Not at hc
            have : (Finset.univ : Finset (Fin 3)) ⊆ cover.colors w := fun c _ => hc c
            have := Finset.card_le_card this
            simp at this; omega
          obtain ⟨c, hc⟩ := this
          refine ⟨{c}, rfl, fun w' hw' h => ?_⟩
          have : w' = w := huniq v hv w' (Finset.mem_of_mem_erase hw') w hw h hvw
          subst this
          exact Finset.disjoint_singleton_left.2 hc
      obtain ⟨p, hp, hpr⟩ := this
      exact ⟨extend_source_cover hv hsource cover p hp hpr⟩
    · push Not at hsrc
      have hne : s.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨v, hv⟩ := hne
      have hsum : ∑ a ∈ s, (s.filter (R a)).card = ∑ b ∈ s, (s.filter (fun a => R a b)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      have hin1 : ∀ b ∈ s, 1 ≤ (s.filter (fun a => R a b)).card := by
        intro b hb
        obtain ⟨a, ha, h⟩ := hsrc b hb
        exact Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, h⟩⟩
      have hle : ∑ a ∈ s, (s.filter (R a)).card ≤ ∑ a ∈ s, 1 := Finset.sum_le_sum (fun a ha => hout a ha)
      have hinex : ∀ b ∈ s, (s.filter (fun a => R a b)).card = 1 := by
        intro b hb
        by_contra hc
        have : ∑ a ∈ s, 1 < ∑ b ∈ s, (s.filter (fun a => R a b)).card :=
          Finset.sum_lt_sum hin1 ⟨b, hb, by have := hin1 b hb; omega⟩
        omega
      have houtex : ∀ a ∈ s, ∃ b ∈ s, R a b := by
        intro a ha
        by_contra hc
        push Not at hc
        have h0 : (s.filter (R a)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact hc
        have : ∑ a ∈ s, (s.filter (R a)).card < ∑ a ∈ s, 1 :=
          Finset.sum_lt_sum (fun a ha => hout a ha) ⟨a, ha, by omega⟩
        have h2 : ∑ a ∈ s, 1 ≤ ∑ b ∈ s, (s.filter (fun a => R a b)).card := Finset.sum_le_sum hin1
        omega
      obtain ⟨u, hu, huv⟩ := hsrc v hv
      obtain ⟨w, hw, hvw⟩ := houtex v hv
      have huv' : u ≠ v := fun e => hirr v (e ▸ huv)
      have hwv : w ≠ v := fun e => hirr v (e ▸ hvw)
      obtain ⟨cover⟩ := hrec v hv
      have hue : u ∈ s.erase v := Finset.mem_erase.2 ⟨huv', hu⟩
      have hwe : w ∈ s.erase v := Finset.mem_erase.2 ⟨hwv, hw⟩
      have husink : IsSink R (s.erase v) u := by
        intro a ha h
        have := huniq u hu a (Finset.mem_of_mem_erase ha) v hv h huv
        exact (Finset.mem_erase.1 ha).1 this
      have hnosink : ∀ a ∈ s, ¬ IsSink R s a := by
        intro a ha h
        obtain ⟨b, hb, hab⟩ := houtex a ha
        exact h b hb hab
      have hothers : ∀ a ∈ s.erase v, a ≠ u → ¬ IsSink R (s.erase v) a := by
        intro a ha hau h
        obtain ⟨b, hb, hab⟩ := houtex a (Finset.mem_of_mem_erase ha)
        by_cases hbv : b = v
        · subst hbv
          have : a = u := Finset.card_le_one.1 (le_of_eq (hinex b hv)) a
            (Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase ha, hab⟩) u (Finset.mem_filter.2 ⟨hu, huv⟩)
          exact hau this
        · exact h b (Finset.mem_erase.2 ⟨hbv, hb⟩) hab
      have h2 : (cover.colors u).card = 2 := by
        rw [cover.size u hue, if_pos husink]
      have hw2 : (cover.colors w).card ≤ 2 := by
        rw [cover.size w hwe]; split_ifs <;> omega
      -- shrink the palette of u to one colour
      have hshr : ∃ cu ∈ cover.colors u, ∃ cv : Fin 3, cv ≠ cu ∧ cv ∉ (if u = w then ({cu} : Finset (Fin 3)) else cover.colors w) := by
        have hne : (cover.colors u).Nonempty := Finset.card_pos.1 (by omega)
        by_cases huw : u = w
        · obtain ⟨cu, hcu⟩ := hne
          refine ⟨cu, hcu, ?_⟩
          have : ∀ c : Fin 3, ∃ d : Fin 3, d ≠ c := by decide
          obtain ⟨d, hd⟩ := this cu
          exact ⟨d, hd, by rw [if_pos huw]; simpa using hd⟩
        · simp only [if_neg huw]
          have hsz : (cover.colors w).card = 1 := by
            rw [cover.size w hwe, if_neg (hothers w hwe (Ne.symm huw))]
          obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hsz
          rw [ha]
          have : ∀ P : Finset (Fin 3), P.card = 2 → ∀ a : Fin 3, ∃ cu ∈ P, ∃ cv : Fin 3, cv ≠ cu ∧ cv ∉ ({a} : Finset (Fin 3)) := by decide
          exact this _ h2 a
      obtain ⟨cu, hcu, cv, hcvu, hcvw⟩ := hshr
      let col : V → Finset (Fin 3) := Function.update (Function.update cover.colors u {cu}) v {cv}
      have colv : col v = {cv} := Function.update_self ..
      have colu : col u = {cu} := by
        show Function.update (Function.update cover.colors u {cu}) v {cv} u = _
        rw [Function.update_of_ne huv', Function.update_self]
      have colo : ∀ a, a ≠ u → a ≠ v → col a = cover.colors a := by
        intro a h1 h3
        show Function.update (Function.update cover.colors u {cu}) v {cv} a = _
        rw [Function.update_of_ne h3, Function.update_of_ne h1]
      have colsub : ∀ a, a ≠ v → col a ⊆ cover.colors a := by
        intro a ha
        by_cases hau : a = u
        · subst hau; rw [colu]; exact Finset.singleton_subset_iff.2 hcu
        · rw [colo a hau ha]
      refine ⟨⟨col, ?_, ?_⟩⟩
      · intro a ha
        rw [if_neg (hnosink a ha)]
        by_cases hav : a = v
        · subst hav; rw [colv]; rfl
        by_cases hau : a = u
        · subst hau; rw [colu]; rfl
        have hae : a ∈ s.erase v := Finset.mem_erase.2 ⟨hav, ha⟩
        rw [colo a hau hav, cover.size a hae, if_neg (hothers a hae hau)]
      · intro a ha b hb hab
        by_cases hav : a = v
        · subst hav
          have hbw : b = w := huniq a ha b hb w hw hab hvw
          rw [hbw, colv, Finset.disjoint_singleton_left]
          by_cases huw : u = w
          · rw [← huw, colu]; simpa using hcvu
          · rw [colo w (Ne.symm huw) hwv]; rw [if_neg huw] at hcvw; exact hcvw
        by_cases hbv : b = v
        · have hau : a = u := Finset.card_le_one.1 (le_of_eq (hinex v hv)) a
            (Finset.mem_filter.2 ⟨ha, hbv ▸ hab⟩) u (Finset.mem_filter.2 ⟨hu, huv⟩)
          rw [hbv, hau, colu, colv, Finset.disjoint_singleton]
          exact Ne.symm hcvu
        exact Disjoint.mono (colsub a hav) (colsub b hbv)
          (cover.proper a (Finset.mem_erase.2 ⟨hav, ha⟩) b (Finset.mem_erase.2 ⟨hbv, hb⟩) hab)

theorem psb {V : Type} (R : V → V → Prop) (hirr : ∀ v, ¬ R v v)
    (s : Finset V) (alpha : ℕ)
    (hout : ∀ v ∈ s, (outgoing R s v).card ≤ 1)
    (hind : ∀ t ⊆ s, (∀ v ∈ t, ∀ w ∈ t, ¬ R v w) → t.card ≤ alpha) :
    s.card + (s.filter (IsSink R s)).card ≤ 3 * alpha := by
  classical
  obtain ⟨cover⟩ := cover_exists R hirr s.card s rfl hout
  have h1 : ∑ v ∈ s, (cover.colors v).card = s.card + (s.filter (IsSink R s)).card := by
    rw [Finset.sum_congr rfl cover.size, Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ => by split_ifs <;> rfl)
  have h2 : ∑ v ∈ s, (cover.colors v).card = ∑ c : Fin 3, (s.filter (fun v => c ∈ cover.colors v)).card := by
    have : ∀ v, (cover.colors v).card = ∑ c : Fin 3, if c ∈ cover.colors v then 1 else 0 := by
      intro v
      rw [← Finset.card_filter, Finset.filter_univ_mem]
    simp only [this]
    rw [Finset.sum_comm]
    simp only [Finset.card_filter]
  rw [← h1, h2]
  have : ∑ c : Fin 3, (s.filter (fun v => c ∈ cover.colors v)).card ≤ ∑ c : Fin 3, alpha := by
    apply Finset.sum_le_sum
    intro c _
    apply hind _ (Finset.filter_subset _ _)
    intro v hv w hw h
    rw [Finset.mem_filter] at hv hw
    exact Finset.disjoint_left.1 (cover.proper v hv.1 w hw.1 h) hv.2 hw.2
  simpa using this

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

open Classical in
theorem msi {M B I Color : Type} {L : ℕ} [Fintype M] [Fintype B]
    (row : RowFamily I Color L) (macroArc : M → M → Prop)
    (label : M → M → Bool) (internalArc : B → B → Prop)
    (hinternal : CoversPairs internalArc) (hcovers : CoversPairs (pairedArc macroArc internalArc))
    (active : M × B → Bool) (candidates markers sinks : Finset (M × B))
    (hdisj : Disjoint candidates markers) (hsinks : sinks ⊆ candidates) (cutoff beta : ℕ)
    (x : (((M × B) × Bool) × I) → Bool)
    (hactive : ∀ v ∈ candidates, passes row cutoff (socketInput x (v, active v)))
    (hbudget : ∀ v ∈ candidates,
      guardCount row (pairedTournamentGuards macroArc label internalArc) v cutoff x ≤ 1)
    (hsink : ∀ v ∈ sinks, ∀ w ∈ candidates, ¬ DirectedConflict macroArc label internalArc active v w)
    (hcap : ∀ marker ∈ markers, ∀ t ⊆ candidates, Independent macroArc label active t →
      (∀ v ∈ t, CleanlyDominates macroArc label active marker.1 v) → t.card ≤ beta) :
    markers.card * (candidates.card + sinks.card) ≤ markers.card * (3 * beta) +
      2 * ((∑ v ∈ candidates, (markers.filter (pairedArc macroArc internalArc v)).card) +
        (∑ marker ∈ markers,
          (candidates.filter fun v => pairedArc macroArc internalArc marker v ∧
            guardActive row cutoff x (pairedCheck label marker v)).card)) := by
  classical
  have hm : ∀ marker ∈ markers, candidates.card + sinks.card ≤ 3 * beta +
      2 * ((candidates.filter fun v => pairedArc macroArc internalArc v marker).card +
      (candidates.filter fun v => pairedArc macroArc internalArc marker v ∧
            guardActive row cutoff x (pairedCheck label marker v)).card) := by
    intro marker hmk
    have hnot : marker ∉ candidates := fun h => Finset.disjoint_left.1 hdisj h hmk
    set clean := candidates.filter (fun v => pairedArc macroArc internalArc marker v ∧
      ¬ guardActive row cutoff x (pairedCheck label marker v)) with hcl
    set bad := (candidates.filter fun v => pairedArc macroArc internalArc v marker) ∪
      (candidates.filter fun v => pairedArc macroArc internalArc marker v ∧
            guardActive row cutoff x (pairedCheck label marker v)) with hbad
    have hsubc : clean ⊆ candidates := Finset.filter_subset _ _
    have hpart : candidates ⊆ clean ∪ bad := by
      intro v hv
      have hne : marker ≠ v := fun e => hnot (e ▸ hv)
      simp only [hcl, hbad, Finset.mem_union, Finset.mem_filter]
      rcases hcovers marker v hne with h | h
      · by_cases ha : guardActive row cutoff x (pairedCheck label marker v)
        · exact Or.inr (Or.inr ⟨hv, h, ha⟩)
        · exact Or.inl ⟨hv, h, ha⟩
      · exact Or.inr (Or.inl ⟨hv, h⟩)
    have hbc : bad.card ≤ (candidates.filter fun v => pairedArc macroArc internalArc v marker).card +
      (candidates.filter fun v => pairedArc macroArc internalArc marker v ∧
            guardActive row cutoff x (pairedCheck label marker v)).card := Finset.card_union_le _ _
    have h1 : candidates.card ≤ clean.card + bad.card :=
      le_trans (Finset.card_le_card hpart) (Finset.card_union_le _ _)
    have h2 : sinks.card ≤ (sinks.filter (· ∈ clean)).card + bad.card := by
      have : sinks ⊆ sinks.filter (· ∈ clean) ∪ bad := by
        intro v hv
        rcases Finset.mem_union.1 (hpart (hsinks hv)) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hv, h⟩)
        · exact Finset.mem_union_right _ h
      exact le_trans (Finset.card_le_card this) (Finset.card_union_le _ _)
    have h3 := psb (DirectedConflict macroArc label internalArc active)
      (dcirr macroArc label internalArc active) clean beta (by
        intro v hv
        have h1 := dcle row macroArc label internalArc active candidates cutoff x hactive v
        have h2 := le_trans h1 (hbudget v (hsubc hv))
        refine le_trans (Finset.card_le_card ?_) h2
        intro w hw
        unfold outgoing at hw
        rw [Finset.mem_filter] at hw ⊢
        exact ⟨hsubc hw.1, hw.2⟩) (by
        intro t ht hind
        refine hcap marker hmk t (ht.trans hsubc) (fun a ha b hb h => ?_) (fun v hv => ?_)
        · rcases chd hinternal active h with h | h
          · exact hind a ha b hb h
          · exact hind b hb a ha h
        · have := ht hv
          rw [hcl, Finset.mem_filter] at this
          exact cleandom row macroArc label internalArc active candidates cutoff x hactive marker v this.1 this.2.1 this.2.2)
    have h4 : (sinks.filter (· ∈ clean)).card ≤ (clean.filter (IsSink (DirectedConflict macroArc label internalArc active) clean)).card := by
      apply Finset.card_le_card
      intro v hv
      rw [Finset.mem_filter] at hv
      refine Finset.mem_filter.2 ⟨hv.2, fun w hw h => hsink v hv.1 w (hsubc hw) h⟩
    omega
  have hs := Finset.sum_le_sum hm
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hs
  have hdc : ∑ marker ∈ markers, (candidates.filter fun v => pairedArc macroArc internalArc v marker).card
      = ∑ v ∈ candidates, (markers.filter (pairedArc macroArc internalArc v)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hdc] at hs
  linarith [hs]

open Classical in
theorem ampb {M B I Color : Type} {L : ℕ} [Fintype M] [Fintype B]
    (row : RowFamily I Color L) (macroArc : M → M → Prop)
    (label : M → M → Bool) (internalArc : B → B → Prop)
    (hinternal : CoversPairs internalArc) (hcovers : CoversPairs (pairedArc macroArc internalArc))
    (active : M × B → Bool) (candidates markers zeros : Finset (M × B))
    (hdisj : Disjoint candidates markers) (hzeros : zeros ⊆ candidates) (cutoff alpha beta : ℕ)
    (x : (((M × B) × Bool) × I) → Bool)
    (hactive : ∀ v ∈ candidates, passes row cutoff (socketInput x (v, active v)))
    (hhigh : ∀ v ∈ markers, ∀ b, passes row cutoff (socketInput x (v, b)))
    (hbudget : ∀ v ∈ candidates,
      guardCount row (pairedTournamentGuards macroArc label internalArc) v cutoff x ≤ 1)
    (hzero : ∀ v ∈ zeros,
      guardCount row (pairedTournamentGuards macroArc label internalArc) v cutoff x = 0)
    (hordinary : ∀ t ⊆ candidates, Independent macroArc label active t → t.card ≤ alpha)
    (hmarked : ∀ marker ∈ markers, ∀ t ⊆ candidates, Independent macroArc label active t →
      (∀ v ∈ t, CleanlyDominates macroArc label active marker.1 v) → t.card ≤ beta) :
    candidates.card + zeros.card + (∑ v ∈ candidates, (markers.filter (pairedArc macroArc internalArc v)).card) ≤ 3 * alpha ∧
      markers.card * (candidates.card + zeros.card + (∑ v ∈ candidates, (markers.filter (pairedArc macroArc internalArc v)).card))
        ≤ markers.card * (3 * beta) + 2 * ((∑ v ∈ candidates, (markers.filter (pairedArc macroArc internalArc v)).card) +
        (∑ marker ∈ markers,
          (candidates.filter fun v => pairedArc macroArc internalArc marker v ∧
            guardActive row cutoff x (pairedCheck label marker v)).card)) := by
  classical
  set sinks := candidates.filter (IsSink (DirectedConflict macroArc label internalArc active) candidates) with hsk
  have hkey : zeros.card + (∑ v ∈ candidates, (markers.filter (pairedArc macroArc internalArc v)).card) ≤ sinks.card := by
    have hz : zeros.card = ∑ v ∈ candidates, if v ∈ zeros then 1 else 0 := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hzeros]
    rw [hz, ← Finset.sum_add_distrib, hsk, Finset.card_filter]
    apply Finset.sum_le_sum
    intro v hv
    have h1 := lmb row macroArc label internalArc active candidates markers hdisj cutoff x hactive hhigh v
    have h2 := hbudget v hv
    by_cases hs : IsSink (DirectedConflict macroArc label internalArc active) candidates v
    · rw [if_pos hs]
      split_ifs with h
      · have := hzero v h; omega
      · omega
    · rw [if_neg hs]
      unfold IsSink at hs
      push Not at hs
      obtain ⟨w, hw, h⟩ := hs
      have : 0 < (candidates.filter (DirectedConflict macroArc label internalArc active v)).card :=
        Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨hw, h⟩⟩
      split_ifs with h
      · have := hzero v h; omega
      · omega
  constructor
  · have h := psb (DirectedConflict macroArc label internalArc active)
      (dcirr macroArc label internalArc active) candidates alpha (by
        intro v hv
        have h1 := dcle row macroArc label internalArc active candidates cutoff x hactive v
        exact le_trans h1 (hbudget v hv)) (by
        intro t ht hind
        refine hordinary t ht (fun a ha b hb h => ?_)
        rcases chd hinternal active h with h | h
        · exact hind a ha b hb h
        · exact hind b hb a ha h)
    rw [← hsk] at h
    omega
  · have h := msi row macroArc label internalArc hinternal hcovers active candidates markers sinks hdisj
      (by rw [hsk]; exact Finset.filter_subset _ _) cutoff beta x hactive hbudget
      (fun v hv => by rw [hsk, Finset.mem_filter] at hv; exact hv.2) hmarked
    refine le_trans (Nat.mul_le_mul_left _ (by omega)) h

theorem _root_.solution
    (row : RowFamily I Color L) (macroArc : M → M → Prop)
    (label : M → M → Bool) (internalArc : B → B → Prop)
    (hinternal : CoversPairs internalArc) (hcovers : CoversPairs (pairedArc macroArc internalArc))
    (active : M × B → Bool) (candidates markers zeros : Finset (M × B))
    (hdisj : Disjoint candidates markers) (hzeros : zeros ⊆ candidates)
    (cutoff alpha beta residual : ℕ) (hm : 0 < markers.card)
    (x : (((M × B) × Bool) × I) → Bool)
    (hactive : ∀ v ∈ candidates, passes row cutoff (socketInput x (v, active v)))
    (hhigh : ∀ v ∈ markers, ∀ b, passes row cutoff (socketInput x (v, b)))
    (hbudget : ∀ v ∈ candidates,
      guardCount row (pairedTournamentGuards macroArc label internalArc) v cutoff x ≤ 1)
    (hzero : ∀ v ∈ zeros,
      guardCount row (pairedTournamentGuards macroArc label internalArc) v cutoff x = 0)
    (hresidual : (∑ v ∈ markers,
      (failedIntoCandidates row macroArc label internalArc candidates cutoff x v).card) ≤ residual)
    (hordinary : ∀ t ⊆ candidates, Independent macroArc label active t → t.card ≤ alpha)
    (hmarked : ∀ marker ∈ markers, ∀ t ⊆ candidates, Independent macroArc label active t →
      (∀ v ∈ t, CleanlyDominates macroArc label active marker.1 v) → t.card ≤ beta) :
    markerForest alpha beta (candidates.card + zeros.card) markers.card residual  := by
  have h := ampb row macroArc label internalArc hinternal hcovers active candidates markers zeros hdisj hzeros cutoff alpha beta x hactive hhigh hbudget hzero hordinary hmarked
  have hres : (∑ marker ∈ markers, (candidates.filter fun v => pairedArc macroArc internalArc marker v ∧
      guardActive row cutoff x (pairedCheck label marker v)).card) ≤ residual := hresidual
  obtain ⟨h1, h2⟩ := h
  generalize (∑ v ∈ candidates, (markers.filter (pairedArc macroArc internalArc v)).card) = T at h1 h2
  unfold markerForest
  split_ifs with hm1
  · rw [hm1, one_mul, one_mul] at h2
    omega
  · have hm2 : 2 ≤ markers.card := by omega
    have : 2 * T ≤ markers.card * T := Nat.mul_le_mul_right _ hm2
    have h3 := Nat.mul_le_mul_left 2 hres
    nlinarith [h2, this, h3]


