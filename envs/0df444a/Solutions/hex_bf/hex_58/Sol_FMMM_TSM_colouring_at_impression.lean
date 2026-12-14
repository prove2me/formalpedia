-- Prove2me | solution 1 for FMMM.TSM.colouring_at_impression
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:41:44.132253+00:00
-- url     : https://prove2.me/submissions/68e5ac27-22a0-4942-87e8-82c9d3033b5b

import Mathlib
import Definitions.hex_72.hex_eb.Def_FMMM_TSM_IsMaxTwoMatching
import Definitions.hex_6a.hex_e1.Def_FMMM_TSM_IsTSMColoring

open FMMM.TSM

private lemma edge_vertices {A J : Type} {p : List (A ⊕ J)} {i : ℕ} {e : A × J}
    (h : pieceEdge p i = some e) :
    (p[i]? = some (.inl e.1) ∧ p[i+1]? = some (.inr e.2)) ∨
    (p[i]? = some (.inr e.2) ∧ p[i+1]? = some (.inl e.1)) := by
  unfold pieceEdge at h
  split at h
  · cases h
    exact Or.inl ⟨by assumption, by assumption⟩
  · cases h
    exact Or.inr ⟨by assumption, by assumption⟩
  · contradiction

private def startsJ {A J : Type} (p : List (A ⊕ J)) : Prop :=
  ∃ j : J, p.head? = some (.inr j)

private def specialPath {A J : Type} (p : List (A ⊕ J)) : Prop :=
  p.Nodup ∧ Even (p.length - 1) ∧ startsJ p

private def indexBlue (s : Prop) (i : ℕ) : Prop :=
  (s ∧ (i ≤ 1 ∨ Odd i)) ∨ (¬s ∧ Even i)

-- At an impression vertex, the parity of its position identifies the starting side.
private lemma impression_parity {A J : Type} {p : List (A ⊕ J)} {F : Finset (A × J)}
    (hedges : ∀ i : ℕ, i + 1 < p.length → ∃ e ∈ F, pieceEdge p i = some e)
    {j : J} (i : ℕ) (hi : p[i]? = some (.inr j)) : Even i ↔ startsJ p := by
  have sides : ∀ t : ℕ, t < p.length →
      (Even t ↔ (startsJ p ↔ ∃ x : J, p[t]? = some (.inr x))) := by
    intro t ht
    induction t with
    | zero => simp [startsJ, List.head?_eq_getElem?]
    | succ t ih =>
      obtain ⟨e, _, he⟩ := hedges t ht
      rw [Nat.even_add_one, ih (by omega)]
      rcases edge_vertices he with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> simp [hl, hr]
  simpa [hi] using sides i (List.getElem?_eq_some_iff.mp hi).choose

private lemma closed_repeats {α : Type} {p : List α} (hlen : 2 ≤ p.length)
    (hc : p.head? = p.getLast?) : ¬p.Nodup := by
  intro hnd
  rw [List.head?_eq_getElem?, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (show 0 < p.length by omega),
      List.getElem?_eq_getElem (show p.length - 1 < p.length by omega)] at hc
  have := hnd.getElem_inj_iff.mp (Option.some.inj hc)
  omega

private lemma alternate_at_impression {s : Prop} {t : ℕ} (ht : 0 < t)
    (hs : s → Even t) : indexBlue s (t - 1) ↔ ¬indexBlue s t := by
  by_cases h : s
  · have := Nat.even_iff.mp (hs h)
    simp [indexBlue, h, Nat.odd_iff]
    omega
  · simp [indexBlue, h, Nat.even_iff]
    omega

-- A single occurrence of the impression suffices: find a blue edge and,
-- unless the degree is one, a red edge as well.
private lemma piece_counts {A J : Type} {p : List (A ⊕ J)} {j : J} {t d b r : ℕ}
    (hlen : 2 ≤ p.length) (ht : p[t]? = some (.inr j))
    (hpar : ∀ i : ℕ, p[i]? = some (.inr j) → (Even i ↔ startsJ p))
    (hshape : (p.Nodup ∧ ((p.head? = some (.inr j) ∨ p.getLast? = some (.inr j)) →
        d = 1)) ∨ p.head? = p.getLast?)
    (hcol : ∀ i : ℕ, i + 1 < p.length →
      (p[i]? = some (.inr j) ∨ p[i+1]? = some (.inr j)) →
      (indexBlue (specialPath p) i → 0 < b) ∧ (¬indexBlue (specialPath p) i → 0 < r)) :
    0 < b ∧ (d = 2 → 0 < r) := by
  let k := p.length - 1
  have hk : 0 < k := by unfold k; omega
  have hklt : k < p.length := by unfold k; omega
  have htk : t ≤ k := by
    have := (List.getElem?_eq_some_iff.mp ht).choose
    unfold k
    omega
  by_cases hend : t = 0 ∨ t = k
  · have hep : p.head? = some (.inr j) ∨ p.getLast? = some (.inr j) := by
      rw [List.head?_eq_getElem?, List.getLast?_eq_getElem?]
      rcases hend with h | h
      · exact Or.inl (h ▸ ht)
      · rw [h] at ht
        exact Or.inr ht
    have first : p.head? = some (.inr j) → 0 < b := by
      intro h
      rw [List.head?_eq_getElem?] at h
      apply (hcol 0 (by omega) (Or.inl h)).1
      by_cases hs : specialPath p <;> simp [indexBlue, hs]
    have lastCol := fun (h : p.getLast? = some (.inr j)) =>
      hcol (k-1) (by omega) (Or.inr (by
        rw [Nat.sub_add_cancel hk]
        exact List.getLast?_eq_getElem?.symm.trans h))
    have lastPar : p.getLast? = some (.inr j) → (Even k ↔ startsJ p) := by
      intro h
      exact hpar k (List.getLast?_eq_getElem?.symm.trans h)
    rcases hshape with ⟨hnd, hd⟩ | hclosed
    · refine ⟨?_, by have := hd hep; omega⟩
      rcases hep with h | h
      · exact first h
      · have hs : specialPath p ↔ Even k :=
          ⟨fun hsp => hsp.2.1, fun he => ⟨hnd, he, (lastPar h).mp he⟩⟩
        apply (lastCol h).1
        simp only [indexBlue, hs, Nat.even_iff, Nat.odd_iff]
        omega
    · have hstart : p.head? = some (.inr j) := hep.elim id (hclosed.trans ·)
      have hend' := hclosed.symm.trans hstart
      have heven := Nat.even_iff.mp ((lastPar hend').mpr ⟨j, hstart⟩)
      have hs : ¬specialPath p := fun hsp => closed_repeats hlen hclosed hsp.1
      refine ⟨first hstart, fun _ => (lastCol hend').2 ?_⟩
      simp [indexBlue, hs, Nat.even_iff]
      omega
  · have htpos : 0 < t := by omega
    have left := hcol (t-1) (by omega) (Or.inr (by rw [Nat.sub_add_cancel htpos]; exact ht))
    have right := hcol t (by omega) (Or.inl ht)
    have halt := alternate_at_impression (s := specialPath p) htpos
      (fun hsp => (hpar t ht).mpr hsp.2.2)
    by_cases h : indexBlue (specialPath p) t
    · exact ⟨right.1 h, fun _ => left.2 (fun hl => halt.mp hl h)⟩
    · exact ⟨left.1 (halt.mpr h), fun _ => right.2 h⟩

theorem solution {A J : Type} [DecidableEq A] [DecidableEq J]
    (E F blue : Finset (A × J)) (hF : IsMaxTwoMatching E F) (hc : IsTSMColoring F blue) (j : J) :
    ((blue.filter (fun e => e.2 = j)).card = 0 ∧ ((F \ blue).filter (fun e => e.2 = j)).card = 0) ∨
    ((blue.filter (fun e => e.2 = j)).card = 1 ∧ ((F \ blue).filter (fun e => e.2 = j)).card = 0) ∨
    ((blue.filter (fun e => e.2 = j)).card = 1 ∧ ((F \ blue).filter (fun e => e.2 = j)).card = 1) := by
  obtain ⟨hsub, pieces, _, hcover, hrules⟩ := hc
  have hbound := hF.1.2.2 j
  have hdiff : (F \ blue).filter (fun e => e.2 = j) =
      F.filter (fun e => e.2 = j) \ blue.filter (fun e => e.2 = j) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hsum := Finset.card_sdiff_add_card_eq_card
    (Finset.filter_subset_filter (fun e : A × J => e.2 = j) hsub)
  rw [← hdiff] at hsum
  by_cases hz : (F.filter (fun e => e.2 = j)).card = 0
  · omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hz)
  obtain ⟨heF, hej⟩ := Finset.mem_filter.mp he
  obtain ⟨p, hp, i, hi⟩ := hcover e heF
  obtain ⟨hedges, hshape, hcolors⟩ := hrules p hp
  have hlen : 2 ≤ p.length := hshape.elim (fun h => h.2.1) (fun h => le_trans (by decide) h.1)
  obtain ⟨t, ht⟩ : ∃ t : ℕ, p[t]? = some (.inr j) := by
    rw [← hej]
    rcases edge_vertices hi with ⟨_, h⟩ | ⟨h, _⟩
    · exact ⟨i+1, h⟩
    · exact ⟨i, h⟩
  suffices h : 0 < (blue.filter (fun e => e.2 = j)).card ∧
      ((F.filter (fun e => e.2 = j)).card = 2 →
        0 < ((F \ blue).filter (fun e => e.2 = j)).card) by omega
  apply piece_counts hlen ht (impression_parity hedges)
  · rcases hshape with ⟨hnd, _, hfirst, hlast⟩ | hcycle
    · refine Or.inl ⟨hnd, ?_⟩
      rintro (h | h)
      · exact hfirst (.inr j) h
      · exact hlast (.inr j) h
    · exact Or.inr hcycle.2.1
  · intro u hu hj
    obtain ⟨f, hf, hfu⟩ := hedges u hu
    have hfj : f.2 = j := by
      rcases edge_vertices hfu with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> simpa [hl, hr] using hj
    have hiff : f ∈ blue ↔ indexBlue (specialPath p) u := hcolors u f hfu
    constructor
    · intro h
      exact Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨hiff.mpr h, hfj⟩⟩
    · intro h
      exact Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hf, fun hb => h (hiff.mp hb)⟩, hfj⟩⟩
