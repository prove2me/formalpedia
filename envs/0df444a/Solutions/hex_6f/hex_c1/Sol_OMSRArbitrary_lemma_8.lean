-- Prove2me | solution 1 for OMSRArbitrary.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:23:22.892821+00:00
-- url     : https://prove2.me/submissions/309a3bde-4050-4963-a11d-e243166376f5

import Mathlib
import Definitions.hex_1b.hex_f5.Def_OMSRArbitrary_PerResource
import Definitions.hex_e4.hex_1c.Def_OMSRArbitrary_Releases

section
open scoped BigOperators
open MeasureTheory
open StochasticRewardMatching.Decomposable (Instance Seeds unitSeeds bestOf Outcome bit)
noncomputable section

namespace OMSRArbitrary.Dev.Core

theorem bestOf_mem {α : Type} (score : α → ℝ) :
    ∀ (L : List α) (a : α), bestOf score L = some a → a ∈ L
  | [], a, h => by simp [bestOf] at h
  | x :: rest, a, h => by
    simp only [bestOf] at h
    rcases hb : bestOf score rest with _ | b
    · simp only [hb] at h; simp at h; simp [h]
    · simp only [hb] at h
      by_cases hs : score b ≤ score x
      · rw [if_pos hs] at h; simp at h; simp [h]
      · rw [if_neg hs] at h; simp at h; subst h
        exact List.mem_cons_of_mem _ (bestOf_mem score rest _ hb)

theorem bestOf_none {α : Type} (score : α → ℝ) :
    ∀ (L : List α), bestOf score L = none → L = []
  | [], _ => rfl
  | x :: rest, h => by
    simp only [bestOf] at h
    rcases hb : bestOf score rest with _ | b
    · simp only [hb] at h; simp at h
    · simp only [hb] at h
      by_cases hs : score b ≤ score x
      · rw [if_pos hs] at h; simp at h
      · rw [if_neg hs] at h; simp at h

theorem bestOf_max {α : Type} (score : α → ℝ) :
    ∀ (L : List α) (a : α), bestOf score L = some a → ∀ b ∈ L, score b ≤ score a
  | [], a, h => by simp [bestOf] at h
  | x :: rest, a, h => by
    intro b hb
    simp only [bestOf] at h
    rcases hbo : bestOf score rest with _ | c
    · simp only [hbo] at h; simp at h; subst h
      have := bestOf_none score rest hbo
      subst this; simp at hb; simp [hb]
    · simp only [hbo] at h
      have ih := bestOf_max score rest c hbo
      by_cases hs : score c ≤ score x
      · rw [if_pos hs] at h; simp at h; subst h
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact le_rfl
        · exact (ih b hb').trans hs
      · rw [if_neg hs] at h; simp at h; subst h
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact le_of_not_ge hs
        · exact ih b hb'

theorem bestOf_sublist {α : Type} (score : α → ℝ) :
    ∀ (L L' : List α) (a : α), L.Nodup → L'.Sublist L → bestOf score L = some a → a ∈ L' →
      bestOf score L' = some a
  | [], L', a, _, _, h, _ => by simp [bestOf] at h
  | x :: rest, L', a, hnd, hsub, h, ha => by
    have hnd' := List.nodup_cons.mp hnd
    cases hsub with
    | cons _ hs =>
      -- L' <+ rest
      have haR : a ∈ rest := hs.subset ha
      simp only [bestOf] at h
      rcases hbo : bestOf score rest with _ | b
      · simp only [hbo] at h; simp at h; subst h; exact absurd haR hnd'.1
      · simp only [hbo] at h
        by_cases hsc : score b ≤ score x
        · rw [if_pos hsc] at h; simp at h; subst h; exact absurd haR hnd'.1
        · rw [if_neg hsc] at h; simp at h; subst h
          exact bestOf_sublist score rest L' _ hnd'.2 hs hbo ha
    | cons_cons _ hs =>
      rename_i L''
      simp only [bestOf] at h ⊢
      rcases hbo : bestOf score rest with _ | b
      · simp only [hbo] at h; simp at h; subst h
        rcases hb2 : bestOf score L'' with _ | b'
        · simp
        · exfalso
          have := bestOf_none score rest hbo
          subst this
          have := bestOf_mem score L'' b' hb2
          simpa using hs.subset this
      · simp only [hbo] at h
        by_cases hsc : score b ≤ score x
        · rw [if_pos hsc] at h; simp at h; subst h
          rcases hb2 : bestOf score L'' with _ | b'
          · simp
          · have hb'm := bestOf_mem score L'' b' hb2
            have := bestOf_max score rest b hbo b' (hs.subset hb'm)
            simp only
            rw [if_pos (this.trans hsc)]
        · rw [if_neg hsc] at h; simp at h; subst h
          have haL'' : b ∈ L'' := by
            rcases List.mem_cons.mp ha with rfl | h2
            · exact absurd (bestOf_mem score rest _ hbo) hnd'.1
            · exact h2
          have := bestOf_sublist score rest L'' b hnd'.2 hs hbo haL''
          rw [this]
          simp [hsc]


variable {n m : ℕ}

theorem pgChoice_list_nodup (D : Instance n m) (g : ℝ → ℝ) (u : Seeds n) (S : Finset (Fin n))
    (t : Fin m) :
    ((List.finRange n).filter (fun k => decide (k ∈ S ∧ (k, t) ∈ D.edges))).Nodup :=
  (List.nodup_finRange n).filter _

theorem pgChoice_sub (D : Instance n m) (g : ℝ → ℝ) (u : Seeds n) {B A : Finset (Fin n)}
    (hBA : B ⊆ A) (t : Fin m) (k : Fin n) (hk : pgChoice D g u A t = some k) (hkB : k ∈ B) :
    pgChoice D g u B t = some k := by
  unfold pgChoice at hk ⊢
  have hsub : ((List.finRange n).filter (fun k => decide (k ∈ B ∧ (k, t) ∈ D.edges))).Sublist
      ((List.finRange n).filter (fun k => decide (k ∈ A ∧ (k, t) ∈ D.edges))) := by
    apply List.monotone_filter_right
    intro a ha
    simp only [decide_eq_true_eq] at ha ⊢
    exact ⟨hBA ha.1, ha.2⟩
  have hmem := bestOf_mem _ _ _ hk
  have hmem2 : k ∈ (List.finRange n).filter (fun k => decide (k ∈ B ∧ (k, t) ∈ D.edges)) := by
    simp only [List.mem_filter, decide_eq_true_eq] at hmem ⊢
    exact ⟨hmem.1, hkB, hmem.2.2⟩
  exact bestOf_sublist _ _ _ _ (pgChoice_list_nodup D g u A t) hsub hk hmem2

theorem pgChoice_none_of_sub (D : Instance n m) (g : ℝ → ℝ) (u : Seeds n) {B A : Finset (Fin n)}
    (hBA : B ⊆ A) (t : Fin m) (hA : pgChoice D g u A t = none) : pgChoice D g u B t = none := by
  rcases hB : pgChoice D g u B t with _ | k
  · rfl
  · exfalso
    have hmem := bestOf_mem _ _ _ hB
    unfold pgChoice at hA hB
    have := bestOf_none _ _ hA
    simp only [List.mem_filter, decide_eq_true_eq] at hmem
    have h2 : k ∈ (List.finRange n).filter (fun k => decide (k ∈ A ∧ (k, t) ∈ D.edges)) := by
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨hmem.1, hBA hmem.2.1, hmem.2.2⟩
    rw [this] at h2; simp at h2

theorem pgChoice_mem (D : Instance n m) (g : ℝ → ℝ) (u : Seeds n) {A : Finset (Fin n)}
    (t : Fin m) (k : Fin n) (hk : pgChoice D g u A t = some k) :
    k ∈ A ∧ (k, t) ∈ D.edges := by
  have := bestOf_mem _ _ _ hk
  simp only [List.mem_filter, decide_eq_true_eq] at this
  exact this.2

theorem pgChoice_max (D : Instance n m) (g : ℝ → ℝ) (u : Seeds n) {A : Finset (Fin n)}
    (t : Fin m) (k : Fin n) (hk : pgChoice D g u A t = some k) (j : Fin n) (hj : j ∈ A)
    (hjt : (j, t) ∈ D.edges) : reducedPrice D g u j t ≤ reducedPrice D g u k t := by
  have := bestOf_max _ _ _ hk j (by
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨List.mem_finRange j, hj, hjt⟩)
  exact this

theorem pgAvail_mono (D : Instance n m) (g : ℝ → ℝ) (u : Seeds n) {B A : Finset (Fin n)}
    (hBA : B ⊆ A) (s : ℕ) (ω : Outcome D) :
    ∀ t, pgAvail D g u B s ω t ⊆ pgAvail D g u A s ω t := by
  intro t
  induction t with
  | zero => simpa [pgAvail] using hBA
  | succ t ih =>
    by_cases h : s ≤ t ∧ t < m
    · have hA' : pgAvail D g u A s ω (t + 1) = (match pgChoice D g u (pgAvail D g u A s ω t) ⟨t, h.2⟩ with
          | some k => if bit D ω (k, ⟨t, h.2⟩) then (pgAvail D g u A s ω t).erase k
              else pgAvail D g u A s ω t
          | none => pgAvail D g u A s ω t) := by simp only [pgAvail, dif_pos h]; rfl
      have hB' : pgAvail D g u B s ω (t + 1) = (match pgChoice D g u (pgAvail D g u B s ω t) ⟨t, h.2⟩ with
          | some k => if bit D ω (k, ⟨t, h.2⟩) then (pgAvail D g u B s ω t).erase k
              else pgAvail D g u B s ω t
          | none => pgAvail D g u B s ω t) := by simp only [pgAvail, dif_pos h]; rfl
      rw [hA', hB']
      rcases hA : pgChoice D g u (pgAvail D g u A s ω t) ⟨t, h.2⟩ with _ | k
      · have hB := pgChoice_none_of_sub D g u ih ⟨t, h.2⟩ hA
        simp only [hB]; exact ih
      · by_cases hkB : k ∈ pgAvail D g u B s ω t
        · have hB := pgChoice_sub D g u ih ⟨t, h.2⟩ k hA hkB
          simp only [hB]
          split_ifs
          · exact Finset.erase_subset_erase _ ih
          · exact ih
        · have hsub : pgAvail D g u B s ω t ⊆ (pgAvail D g u A s ω t).erase k := by
            intro x hx
            exact Finset.mem_erase.mpr ⟨fun hxk => hkB (by rw [← hxk]; exact hx), ih hx⟩
          have hB1 : (match pgChoice D g u (pgAvail D g u B s ω t) ⟨t, h.2⟩ with
              | some k => if bit D ω (k, ⟨t, h.2⟩) then (pgAvail D g u B s ω t).erase k
                  else pgAvail D g u B s ω t
              | none => pgAvail D g u B s ω t) ⊆ pgAvail D g u B s ω t := by
            rcases pgChoice D g u (pgAvail D g u B s ω t) ⟨t, h.2⟩ with _ | k'
            · exact le_rfl
            · simp only
              split_ifs
              · exact Finset.erase_subset _ _
              · exact le_rfl
          refine hB1.trans ?_
          simp only
          split_ifs
          · exact hsub
          · exact ih
    · have e1 : pgAvail D g u A s ω (t + 1) = pgAvail D g u A s ω t := by simp only [pgAvail, dif_neg h]
      have e2 : pgAvail D g u B s ω (t + 1) = pgAvail D g u B s ω t := by simp only [pgAvail, dif_neg h]
      rw [e1, e2]; exact ih


theorem one_sub_g_pos (g : ℝ → ℝ) (hg_mono : MonotoneOn g (Set.Icc 0 1)) (hg_one : g 1 < 1)
    (u : Seeds n) (hu : unitSeeds u) (k : Fin n) : 0 < 1 - g (u k) := by
  have := hg_mono (hu k) ⟨zero_le_one, le_rfl⟩ (hu k).2
  linarith

theorem reducedPrice_nonneg (D : Instance n m) (hr : ∀ k, 0 < D.reward k)
    (hp : ∀ e ∈ D.edges, 0 < D.probability e) (g : ℝ → ℝ) (hg_mono : MonotoneOn g (Set.Icc 0 1))
    (hg_one : g 1 < 1) (u : Seeds n) (hu : unitSeeds u) (k : Fin n) (t : Fin m)
    (hkt : (k, t) ∈ D.edges) : 0 ≤ reducedPrice D g u k t := by
  unfold reducedPrice
  have := one_sub_g_pos g hg_mono hg_one u hu k
  have := hr k
  have := hp _ hkt
  positivity

theorem pgPrice_mono (D : Instance n m) (hr : ∀ k, 0 < D.reward k)
    (hp : ∀ e ∈ D.edges, 0 < D.probability e) (g : ℝ → ℝ) (hg_mono : MonotoneOn g (Set.Icc 0 1))
    (hg_one : g 1 < 1) (u : Seeds n) (hu : unitSeeds u) {B A : Finset (Fin n)} (hBA : B ⊆ A)
    (ω : Outcome D) (t : Fin m) :
    pgPrice D g u B 0 ω t ≤ pgPrice D g u A 0 ω t := by
  have hmono := pgAvail_mono D g u hBA 0 ω t.val
  unfold pgPrice pgProbe
  simp only [Nat.zero_le, if_true]
  rcases hA : pgChoice D g u (pgAvail D g u A 0 ω t.val) t with _ | k
  · have := pgChoice_none_of_sub D g u hmono t hA
    simp [this]
  · have hk := pgChoice_mem D g u t k hA
    rcases hB : pgChoice D g u (pgAvail D g u B 0 ω t.val) t with _ | k'
    · simpa using reducedPrice_nonneg D hr hp g hg_mono hg_one u hu k t hk.2
    · have hk' := pgChoice_mem D g u t k' hB
      exact pgChoice_max D g u t k hA k' (hmono hk'.1) hk'.2


end OMSRArbitrary.Dev.Core
end
end

section
open scoped BigOperators
open MeasureTheory
open StochasticRewardMatching.Decomposable (Instance Seeds unitSeeds)
noncomputable section

namespace OMSRArbitrary

theorem chk_lemma_8 {n m : ℕ} (D : Instance n m) (hr : ∀ k, 0 < D.reward k)
    (hp : ∀ e ∈ D.edges, 0 < D.probability e)
    (g : ℝ → ℝ) (hg_cont : ContinuousOn g (Set.Icc 0 1)) (hg_mono : MonotoneOn g (Set.Icc 0 1))
    (hg_maps : Set.MapsTo g (Set.Icc 0 1) (Set.Icc 0 1)) (hg_one : g 1 < 1)
    (u : Seeds n) (hu : unitSeeds u) (i : Fin n) (z : Seeds m) :
    (∀ t : Fin m, pgAvail D g u (Finset.univ.erase i) 0 (corrOutcome D z) t.val ⊆
      pgAvail D g u Finset.univ 0 (corrOutcome D z) t.val) ∧
    (∀ t : Fin m, pgPrice D g u (Finset.univ.erase i) 0 (corrOutcome D z) t ≤
      pgPrice D g u Finset.univ 0 (corrOutcome D z) t) ∧
    (∀ t : Fin m, (i, t) ∈ D.edges → 0 ≤ boost D g u i z t) := by
  have hsub : Finset.univ.erase i ⊆ (Finset.univ : Finset (Fin n)) := Finset.erase_subset _ _
  have h2 : ∀ t : Fin m, pgPrice D g u (Finset.univ.erase i) 0 (corrOutcome D z) t ≤
      pgPrice D g u Finset.univ 0 (corrOutcome D z) t := fun t =>
    Dev.Core.pgPrice_mono D hr hp g hg_mono hg_one u hu hsub _ t
  refine ⟨fun t => Dev.Core.pgAvail_mono D g u hsub 0 _ t.val, h2, ?_⟩
  intro t hit
  unfold boost
  have := hr i
  have := hp _ hit
  have := h2 t
  apply div_nonneg (by linarith) (by positivity)

end OMSRArbitrary
end
end

theorem solution : type_of% @OMSRArbitrary.chk_lemma_8 := @OMSRArbitrary.chk_lemma_8
