-- Prove2me | solution 1 for CountingLinExt33.eq_5
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T07:08:10.681063+00:00
-- url     : https://prove2.me/submissions/37fc4e51-6524-43e3-9f4c-9b17d33852de

import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main
open CountingLinExt33

private noncomputable def firstPattern {n k : ℕ} (P : PartialOrder (Fin n))
    (B : Finset (Fin n)) (rank : Fin n ≃ Fin k) (v : Fin n) : Option (Fin n) := by
  classical
  exact if h : v ∈ B ∧ (successors P B v).Nonempty then
    some (rank.symm (((successors P B v).image rank).min' (h.2.image rank)))
  else none

private theorem first_spec {n k : ℕ} (P : PartialOrder (Fin n))
    (B : Finset (Fin n)) (rank : Fin n ≃ Fin k) {v : Fin n}
    (h : v ∈ B ∧ (successors P B v).Nonempty) :
    ∃ y ∈ successors P B v, firstPattern P B rank v = some y ∧
      ∀ z ∈ successors P B v, rank y ≤ rank z := by
  classical
  let S := successors P B v
  let x := (S.image rank).min' (h.2.image rank)
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (Finset.min'_mem (S.image rank) (h.2.image rank))
  refine ⟨y, hy, ?_, fun z hz => ?_⟩
  · rw [firstPattern, dif_pos h, ← hyx, Equiv.symm_apply_apply]
  · rw [hyx]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem rank hz)

private theorem first_none {n k : ℕ} (P : PartialOrder (Fin n))
    (B : Finset (Fin n)) (rank : Fin n ≃ Fin k) {v : Fin n}
    (h : v ∉ B ∨ ¬ (successors P B v).Nonempty) :
    firstPattern P B rank v = none := by
  classical
  rw [firstPattern, dif_neg]
  exact fun hv => h.elim (fun hb => hb hv.1) (fun hs => hs hv.2)

private theorem first_isPattern {n k : ℕ} (P : PartialOrder (Fin n))
    (B : Finset (Fin n)) (rank : Fin n ≃ Fin k) : IsPattern P B (firstPattern P B rank) :=
  fun _ => ⟨fun h => let ⟨y, hy, heq, _⟩ := first_spec P B rank h; ⟨y, hy, heq⟩,
    first_none P B rank⟩

private theorem first_le {n k : ℕ} (P : PartialOrder (Fin n))
    (B : Finset (Fin n)) (rank : Fin n ≃ Fin k) {v y z : Fin n}
    (hv : v ∈ B) (hy : firstPattern P B rank v = some y) (hz : z ∈ successors P B v) :
    rank y ≤ rank z := by
  obtain ⟨a, _, ha, hmin⟩ := first_spec P B rank ⟨hv, ⟨z, hz⟩⟩
  obtain rfl := Option.some.inj (hy.symm.trans ha)
  exact hmin z hz

private theorem path_lt {n k : ℕ} {r : Fin n → Fin n → Prop} (rank : Fin n ≃ Fin k)
    (hr : ∀ x y, r x y → rank x < rank y) {x y : Fin n} (h : Relation.TransGen r x y) :
    rank x < rank y := by
  induction h with
  | single h => exact hr _ _ h
  | tail _ h ih => exact ih.trans (hr _ _ h)

private theorem first_compatible {n k : ℕ} (P : PartialOrder (Fin n))
    (B : Finset (Fin n)) (rank : Fin n ≃ Fin k)
    (hp : ∀ x y, P.lt x y → rank x < rank y) : Compatible P B (firstPattern P B rank) := by
  refine ⟨first_isPattern P B rank, fun x h => (lt_irrefl (rank x)) (path_lt rank ?_ h)⟩
  intro a b hab
  rcases hab with hab | ⟨v, hv, ha, hb, hne⟩
  · exact hp _ _ hab
  · exact lt_of_le_of_ne (first_le P B rank hv ha hb) (fun he => hne (rank.injective he))

private theorem lt_of_edge {n : ℕ} {r : Fin n → Fin n → Prop}
    (h : ∀ x, ¬ Relation.TransGen r x x) {x y : Fin n} (hxy : r x y) :
    (reachOrder r h).lt x y := by
  have hp := Relation.TransGen.single hxy
  refine ⟨Or.inr hp, ?_⟩
  rintro (rfl | hyx)
  · exact h _ hp
  · exact h x (hp.trans hyx)

private theorem extension_lt {n : ℕ} {P : PartialOrder (Fin n)}
    {π : Fin n ≃ Fin (Fintype.card (Fin n))}
    (hπ : π ∈ @FCP.Order.LinearExtensions (Fin n) _ P)
    {x y : Fin n} (hxy : P.lt x y) : π x < π y := by
  obtain ⟨hle, hnle⟩ := (P.lt_iff_le_not_ge x y).1 hxy
  exact lt_of_le_of_ne (hπ x y hle) (fun he => hnle ((π.injective he) ▸ P.le_refl x))

theorem solution (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n)) (_hB : Antichain P B) :
    (∀ π ∈ @FCP.Order.LinearExtensions (Fin n) _ P,
        ∃! g : Fin n → Option (Fin n), Compatible P B g ∧ PlacesFirst P B g π) ∧
    (∀ (g : Fin n → Option (Fin n)) (hg : Compatible P B g)
        (π : Fin n ≃ Fin (Fintype.card (Fin n))),
        π ∈ @FCP.Order.LinearExtensions (Fin n) _ (patternOrder P B g hg) ↔
          π ∈ @FCP.Order.LinearExtensions (Fin n) _ P ∧ PlacesFirst P B g π) ∧
    extensionCount P =
      patternSum P B (fun g hg => extensionCount (patternOrder P B g hg)) := by
  classical
  have unique (π : Fin n ≃ Fin (Fintype.card (Fin n)))
      (hπ : π ∈ @FCP.Order.LinearExtensions (Fin n) _ P) :
      ∃! g : Fin n → Option (Fin n), Compatible P B g ∧ PlacesFirst P B g π := by
    refine ⟨firstPattern P B π, ⟨first_compatible P B π (fun _ _ => extension_lt hπ), ?_⟩, ?_⟩
    · intro v hv y hy z hz
      exact first_le P B π hv hy hz
    · intro g hg
      funext v
      by_cases hv : v ∈ B ∧ (successors P B v).Nonempty
      · obtain ⟨y, hy, hey⟩ := (hg.1.1 v).1 hv
        obtain ⟨z, hz, hez, hmin⟩ := first_spec P B π hv
        have he : y = z := π.injective (le_antisymm (hg.2 v hv.1 y hey z hz) (hmin y hy))
        rw [hey, hez, he]
      · have hv' : v ∉ B ∨ ¬ (successors P B v).Nonempty := not_and_or.1 hv
        rw [(hg.1.1 v).2 hv', first_none P B π hv']
  have fiber (g : Fin n → Option (Fin n)) (hg : Compatible P B g)
      (π : Fin n ≃ Fin (Fintype.card (Fin n))) :
      π ∈ @FCP.Order.LinearExtensions (Fin n) _ (patternOrder P B g hg) ↔
        π ∈ @FCP.Order.LinearExtensions (Fin n) _ P ∧ PlacesFirst P B g π := by
    constructor
    · intro hπ
      constructor
      · intro x y hxy
        rcases @lt_or_eq_of_le _ P x y hxy with hlt | rfl
        · exact (extension_lt hπ (lt_of_edge hg.2 (Or.inl hlt))).le
        · exact le_rfl
      · intro v hv y hy z hz
        by_cases h : y = z
        · exact h ▸ le_rfl
        · exact (extension_lt hπ (lt_of_edge hg.2 (Or.inr ⟨v, hv, hy, hz, h⟩))).le
    · rintro ⟨hπ, hfirst⟩ x y hxy
      rcases hxy with rfl | hxy
      · exact le_rfl
      · apply (path_lt π ?_ hxy).le
        intro a b hab
        rcases hab with hab | ⟨v, hv, ha, hb, hne⟩
        · exact extension_lt hπ hab
        · exact lt_of_le_of_ne (hfirst v hv a ha b hb) (fun he => hne (π.injective he))
  refine ⟨unique, fiber, ?_⟩
  let Patterns := {g : Fin n → Option (Fin n) // Compatible P B g}
  let Extensions := ↥(@FCP.Order.LinearExtensions (Fin n) _ P)
  let Fiber (g : Patterns) := ↥(@FCP.Order.LinearExtensions (Fin n) _ (patternOrder P B g.1 g.2))
  let forget (s : (g : Patterns) × Fiber g) : Extensions :=
    ⟨s.2.1, ((fiber s.1.1 s.1.2 s.2.1).1 s.2.2).1⟩
  have hbij : Function.Bijective forget := by
    constructor
    · rintro ⟨g, x⟩ ⟨g', y⟩ he
      have hxy : x.val = y.val := congrArg Subtype.val he
      have hx := ((fiber g.1 g.2 x.1).1 x.2)
      have hy := ((fiber g'.1 g'.2 y.1).1 y.2)
      obtain ⟨w, _, hw⟩ := unique x.1 hx.1
      have heq : g = g' := Subtype.ext ((hw g.1 ⟨g.2, hx.2⟩).trans
        (hw g'.1 ⟨g'.2, hxy.symm ▸ hy.2⟩).symm)
      cases heq
      exact congrArg (Sigma.mk g) (Subtype.ext hxy)
    · intro x
      obtain ⟨g, hg, _⟩ := unique x.1 x.2
      exact ⟨⟨⟨g, hg.1⟩, ⟨x.1, (fiber g hg.1 x.1).2 ⟨x.2, hg.2⟩⟩⟩, rfl⟩
  let : (g : Patterns) → Fintype (Fiber g) := fun _ => Fintype.ofFinite _
  let : Fintype Extensions := Fintype.ofFinite _
  have hcard := Fintype.card_congr (Equiv.ofBijective forget hbij)
  rw [Fintype.card_sigma] at hcard
  change Nat.card Extensions = patternSum P B (fun g hg => Nat.card (Fiber ⟨g, hg⟩))
  unfold patternSum
  simpa only [Nat.card_eq_fintype_card] using hcard.symm
