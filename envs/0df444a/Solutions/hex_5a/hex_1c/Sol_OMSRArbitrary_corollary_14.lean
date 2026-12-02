-- Prove2me | solution 1 for OMSRArbitrary.corollary_14
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:23:23.51628+00:00
-- url     : https://prove2.me/submissions/2aad0551-109b-4943-98a9-022d03d9e23c

import Mathlib
import Definitions.hex_1b.hex_f5.Def_OMSRArbitrary_PerResource
import Definitions.hex_e4.hex_1c.Def_OMSRArbitrary_Releases
import Theorems.hex_49.hex_79.Thm_OMSRArbitrary_lemma_13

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

theorem pgChoice_none_iff (D : Instance n m) (g : ℝ → ℝ) (u : Seeds n) {A : Finset (Fin n)}
    (t : Fin m) (hA : pgChoice D g u A t = none) (j : Fin n) (hj : j ∈ A) :
    (j, t) ∉ D.edges := by
  intro hjt
  unfold pgChoice at hA
  have := bestOf_none _ _ hA
  have h2 : j ∈ (List.finRange n).filter (fun k => decide (k ∈ A ∧ (k, t) ∈ D.edges)) := by
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨List.mem_finRange j, hj, hjt⟩
  rw [this] at h2; simp at h2


theorem pgAvail_succ_eq (D : Instance n m) (g : ℝ → ℝ) (u : Seeds n) (S : Finset (Fin n))
    (s : ℕ) (ω : Outcome D) (t : ℕ) (h : s ≤ t ∧ t < m) :
    pgAvail D g u S s ω (t + 1) =
      (match pgChoice D g u (pgAvail D g u S s ω t) ⟨t, h.2⟩ with
        | some k => if bit D ω (k, ⟨t, h.2⟩) then (pgAvail D g u S s ω t).erase k
            else pgAvail D g u S s ω t
        | none => pgAvail D g u S s ω t) := by
  simp only [pgAvail, dif_pos h]; rfl

theorem pgAvail_succ_eq' (D : Instance n m) (g : ℝ → ℝ) (u : Seeds n) (S : Finset (Fin n))
    (s : ℕ) (ω : Outcome D) (t : ℕ) (h : ¬ (s ≤ t ∧ t < m)) :
    pgAvail D g u S s ω (t + 1) = pgAvail D g u S s ω t := by
  simp only [pgAvail, dif_neg h]

theorem pgAvail_before (D : Instance n m) (g : ℝ → ℝ) (u : Seeds n) (S : Finset (Fin n))
    (s : ℕ) (ω : Outcome D) : ∀ t, t ≤ s → pgAvail D g u S s ω t = S := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    rw [pgAvail_succ_eq' D g u S s ω t (by omega)]
    exact ih (by omega)

theorem pgProbe_eq (D : Instance n m) (g : ℝ → ℝ) (u : Seeds n) (S : Finset (Fin n))
    (s : ℕ) (ω : Outcome D) (t : Fin m) (hst : s ≤ t.val) :
    pgProbe D g u S s ω t = pgChoice D g u (pgAvail D g u S s ω t.val) t := by
  simp [pgProbe, hst]

theorem bit_corr (D : Instance n m) (z : Seeds m) (k : Fin n) (t : Fin m) (h : (k, t) ∈ D.edges) :
    bit D (corrOutcome D z) (k, t) = decide (z t ≤ D.probability (k, t)) := by
  simp [bit, corrOutcome, h]

theorem lemma13_inv (D : Instance n m) (g : ℝ → ℝ) (u : Seeds n) (i : Fin n) (z : Seeds m)
    (S : Finset (Fin n)) (hiS : i ∉ S) (s : ℕ)
    (hrun : ∀ t : Fin m, s ≤ t.val →
      ¬ pgMatchesAt D g u (insert i S) s (corrOutcome D z) i t ∧
        ¬ releasesAt D g u (insert i S) s z i t) :
    ∀ d, i ∉ pgAvail D g u S s (corrOutcome D z) (s + d) ∧
      pgAvail D g u (insert i S) s (corrOutcome D z) (s + d) =
        insert i (pgAvail D g u S s (corrOutcome D z) (s + d)) := by
  intro d
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    rw [pgAvail_before D g u S s _ s le_rfl, pgAvail_before D g u (insert i S) s _ s le_rfl]
    exact ⟨hiS, rfl⟩
  | succ d ih =>
    obtain ⟨ih1, ih2⟩ := ih
    by_cases h : s ≤ s + d ∧ s + d < m
    · have hs : s ≤ s + d := h.1
      have e1 := pgAvail_succ_eq D g u (insert i S) s (corrOutcome D z) (s + d) h
      have e2 := pgAvail_succ_eq D g u S s (corrOutcome D z) (s + d) h
      have hrun' := hrun ⟨s + d, h.2⟩ hs
      rw [← Nat.add_assoc, e1, e2, ih2]
      set A2 := pgAvail D g u S s (corrOutcome D z) (s + d) with hA2
      have hsub : A2 ⊆ insert i A2 := Finset.subset_insert _ _
      rcases hc1 : pgChoice D g u (insert i A2) ⟨s + d, h.2⟩ with _ | k
      · have := pgChoice_none_of_sub D g u hsub ⟨s + d, h.2⟩ hc1
        simp only [this]; exact ⟨ih1, trivial⟩
      · by_cases hki : k = i
        · subst hki
          -- probes i
          have hpr : pgProbe D g u (insert k S) s (corrOutcome D z) ⟨s + d, h.2⟩ = some k := by
            rw [pgProbe_eq D g u _ s _ ⟨s + d, h.2⟩ hs, ih2]; exact hc1
          have hedge := (pgChoice_mem D g u ⟨s + d, h.2⟩ k hc1).2
          have hbit : bit D (corrOutcome D z) (k, ⟨s + d, h.2⟩) = false := by
            by_contra hb
            apply hrun'.1
            exact ⟨hpr, by simpa using hb⟩
          have hba : bestAlt D g u (insert k S) s (corrOutcome D z) k ⟨s + d, h.2⟩ =
              pgChoice D g u A2 ⟨s + d, h.2⟩ := by
            unfold bestAlt
            rw [ih2]
            congr 1
            ext x; simp only [Finset.mem_erase, Finset.mem_insert]
            constructor
            · rintro ⟨hx, rfl | hx'⟩
              · exact absurd rfl hx
              · exact hx'
            · intro hx; exact ⟨fun h' => ih1 (h' ▸ hx), Or.inr hx⟩
          rcases hc2 : pgChoice D g u A2 ⟨s + d, h.2⟩ with _ | J
          · simp only [hbit, hc2, Bool.false_eq_true, if_false]; exact ⟨ih1, trivial⟩
          · have hJ : bit D (corrOutcome D z) (J, ⟨s + d, h.2⟩) = false := by
              have hJe := (pgChoice_mem D g u ⟨s + d, h.2⟩ J hc2).2
              rw [bit_corr D z J ⟨s + d, h.2⟩ hJe]
              by_contra hb
              apply hrun'.2
              refine ⟨hpr, J, by rw [hba, hc2], ?_, ?_⟩
              · rw [bit_corr D z k ⟨s + d, h.2⟩ hedge] at hbit
                simpa using hbit
              · simpa using hb
            simp only [hbit, hc2, hJ, Bool.false_eq_true, if_false]
            exact ⟨ih1, trivial⟩
        · have hkA2 : k ∈ A2 := by
            have := (pgChoice_mem D g u ⟨s + d, h.2⟩ k hc1).1
            simpa [hki] using this
          have hc2 := pgChoice_sub D g u hsub ⟨s + d, h.2⟩ k hc1 hkA2
          simp only [hc2]
          split_ifs
          · refine ⟨fun hh => ih1 (Finset.mem_of_mem_erase hh), ?_⟩
            ext x; simp only [Finset.mem_erase, Finset.mem_insert]
            constructor
            · rintro ⟨hx, rfl | hx'⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hx, hx'⟩
            · rintro (rfl | ⟨hx, hx'⟩)
              · exact ⟨fun h' => hki h'.symm, Or.inl rfl⟩
              · exact ⟨hx, Or.inr hx'⟩
          · exact ⟨ih1, rfl⟩
    · rw [← Nat.add_assoc, pgAvail_succ_eq' D g u _ s _ _ h, pgAvail_succ_eq' D g u _ s _ _ h]
      exact ⟨ih1, ih2⟩


end OMSRArbitrary.Dev.Core
end
end

section
open scoped BigOperators
open MeasureTheory
open StochasticRewardMatching.Decomposable (Instance Seeds unitSeeds)
noncomputable section

namespace OMSRArbitrary

theorem chk_corollary_14 {n m : ℕ} (D : Instance n m) (hr : ∀ k, 0 < D.reward k)
    (hp : ∀ e ∈ D.edges, 0 < D.probability e)
    (g : ℝ → ℝ) (hg_cont : ContinuousOn g (Set.Icc 0 1)) (hg_mono : MonotoneOn g (Set.Icc 0 1))
    (hg_maps : Set.MapsTo g (Set.Icc 0 1) (Set.Icc 0 1)) (hg_one : g 1 < 1)
    (c : ℝ → ℝ) (hc_int : IntegrableOn c (Set.Icc 0 1))
    (hc_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ c x) (hc_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, c x ≤ g x)
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hρr : ∀ j k, ρ * D.reward j ≤ D.reward k)
    (u : Seeds n) (hu : unitSeeds u) (i : Fin n) (z : Seeds m)
    (hnm : ¬ pgMatches D g u Finset.univ 0 (corrOutcome D z) i)
    (hnr : ∀ τ : Fin m, ¬ releasesAt D g u Finset.univ 0 z i τ) :
    Tset D g u i z = ∅ ∧ Mmax D g c ρ u i z = 0 := by
  have hins : insert i (Finset.univ.erase i) = (Finset.univ : Finset (Fin n)) :=
    Finset.insert_erase (Finset.mem_univ i)
  have hiS : i ∉ Finset.univ.erase i := by simp
  have l13 := OMSRArbitrary.lemma_13 D hr hp g hg_cont hg_mono hg_maps hg_one u hu i z
    (Finset.univ.erase i) hiS 0 (by
      intro t _
      rw [hins]
      exact ⟨fun h => hnm ⟨t, h⟩, hnr t⟩)
  rw [hins] at l13
  have hT : Tset D g u i z = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro t ht
    simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨hit, hδ, hz⟩ := ht
    -- i is available in PG(u) at t
    have hinv := Dev.Core.lemma13_inv D g u i z (Finset.univ.erase i) hiS 0 (by
      intro t _
      rw [hins]
      exact ⟨fun h => hnm ⟨t, h⟩, hnr t⟩)
    rw [hins] at hinv
    have key := hinv t.val
    simp only [Nat.zero_add] at key
    obtain ⟨h1, h2⟩ := key
    have hprobe := Dev.Core.pgProbe_eq D g u Finset.univ 0 (corrOutcome D z) t (Nat.zero_le _)
    have hiA : i ∈ pgAvail D g u Finset.univ 0 (corrOutcome D z) t.val := by rw [h2]; simp
    have hne : ∃ k, pgChoice D g u (pgAvail D g u Finset.univ 0 (corrOutcome D z) t.val) t = some k := by
      rcases h : pgChoice D g u (pgAvail D g u Finset.univ 0 (corrOutcome D z) t.val) t with _ | k
      · exact absurd hit (Dev.Core.pgChoice_none_iff D g u t h i hiA)
      · exact ⟨k, rfl⟩
    obtain ⟨k, hk⟩ := hne
    have hki : k ≠ i := by
      rintro rfl
      apply hnm
      refine ⟨t, ?_, ?_⟩
      · rw [hprobe, hk]
      · rw [Dev.Core.bit_corr D z k t hit]; simpa using hz
    have hk1 : pgProbe D g u Finset.univ 0 (corrOutcome D z) t = some k := by rw [hprobe, hk]
    obtain ⟨hpe, _⟩ := l13.2 t (Nat.zero_le _) (by rw [hk1]; simpa using hki)
    have hpr : pgPrice D g u (Finset.univ.erase i) 0 (corrOutcome D z) t = reducedPrice D g u k t := by
      unfold pgPrice; rw [← hpe, hk1]
    have hge : reducedPrice D g u i t ≤ reducedPrice D g u k t :=
      Dev.Core.pgChoice_max D g u t k hk i hiA hit
    have hrp : 0 < D.reward i * D.probability (i, t) := mul_pos (hr i) (hp _ hit)
    have : 1 - g (u i) ≤ piW D g u i z t := by
      unfold piW
      rw [hpr, le_div_iff₀ hrp]
      unfold reducedPrice at hge ⊢
      linarith
    unfold deltaW at hδ
    linarith
  refine ⟨hT, ?_⟩
  unfold Mmax finMax
  rw [hT]; simp

end OMSRArbitrary
end
end

theorem solution : type_of% @OMSRArbitrary.chk_corollary_14 := @OMSRArbitrary.chk_corollary_14
