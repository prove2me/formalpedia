-- Prove2me | solution 1 for SensitivityPseudoforest.population_sinks_bound
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:07:21.986544+00:00
-- url     : https://prove2.me/submissions/dc6cb914-5a7e-4fc6-abb3-90975a07f094

import Definitions.hex_84.hex_0d.Def_Sensitivity214439_PairedSemantic_Solutions_PseudoforestCover
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic
import Mathlib.Tactic.Tauto

namespace SensitivityPseudoforest
end SensitivityPseudoforest


/-!
Three independent palettes for a finite orientation of outdegree at most one.
Sinks receive two colors, all other vertices one. This directly gives the
population-plus-sinks inequality without classifying connected components.
-/
open SensitivityPseudoforest
open scoped Classical BigOperators
set_option autoImplicit false
variable {V : Type}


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

theorem _root_.solution (R : V → V → Prop) (hirr : ∀ v, ¬ R v v)
    (s : Finset V) (alpha : ℕ)
    (hout : ∀ v ∈ s, (outgoing R s v).card ≤ 1)
    (hind : ∀ t ⊆ s, (∀ v ∈ t, ∀ w ∈ t, ¬ R v w) → t.card ≤ alpha) :
    s.card + (s.filter (IsSink R s)).card ≤ 3 * alpha  := by
  exact psb R hirr s alpha hout hind


