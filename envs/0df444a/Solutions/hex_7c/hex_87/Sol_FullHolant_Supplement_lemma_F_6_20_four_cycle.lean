-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_20_four_cycle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:58:23.048876+00:00
-- url     : https://prove2.me/submissions/8494157f-0b53-4554-b642-a266366d899e

import Mathlib

set_option autoImplicit false

open Finset

theorem solution {m : ℕ} (σ τ : Fin m → Fin m) (hσ : ∀ u, σ (σ u) = u) (hτ : ∀ u, τ (τ u) = u)
    (hσf : ∀ u, σ u ≠ u) (hτf : ∀ u, τ u ≠ u)
    (G : SimpleGraph (Fin m)) (hG : ∀ u v, G.Adj u v ↔ u ≠ v ∧ (v = σ u ∨ v = τ u))
    (hb : 2 * (Nat.card G.ConnectedComponent + 1) = m) :
    (univ.filter (fun u => σ u ≠ τ u)).card = 4 := by
  classical
  set D := univ.filter (fun u => σ u ≠ τ u) with hD
  set Dc := univ.filter (fun u => ¬ (σ u ≠ τ u)) with hDc
  have memD : ∀ u, u ∈ D ↔ σ u ≠ τ u := by intro u; simp [hD]
  have memDc : ∀ u, u ∈ Dc ↔ σ u = τ u := by intro u; simp [hDc]
  -- D is closed under both matchings
  have hDσ : ∀ u, u ∈ D → σ u ∈ D := by
    intro u hu
    rw [memD] at hu ⊢
    rw [hσ]
    intro h
    apply hu
    have := congrArg τ h
    rw [hτ] at this
    exact this.symm
  have hDτ : ∀ u, u ∈ D → τ u ∈ D := by
    intro u hu
    rw [memD] at hu ⊢
    rw [hτ]
    intro h
    apply hu
    have := congrArg σ h
    rw [hσ] at this
    exact this.symm
  have hDσ' : ∀ u, σ u ∈ D → u ∈ D := fun u h => by simpa [hσ] using hDσ (σ u) h
  have hDτ' : ∀ u, τ u ∈ D → u ∈ D := fun u h => by simpa [hτ] using hDτ (τ u) h
  -- adjacency and reachability preserve membership in D
  have hadjD : ∀ u v, G.Adj u v → (u ∈ D ↔ v ∈ D) := by
    intro u v h
    rcases ((hG u v).mp h).2 with rfl | rfl
    · exact ⟨hDσ u, hDσ' u⟩
    · exact ⟨hDτ u, hDτ' u⟩
  have hreachD : ∀ u v, G.Reachable u v → (u ∈ D ↔ v ∈ D) := by
    intro u v ⟨p⟩
    induction p with
    | nil => exact Iff.rfl
    | cons h _ ih => exact (hadjD _ _ h).trans ih
  -- outside D, a component is a common edge
  have hout : ∀ u, u ∉ D → ∀ v, G.Reachable u v → v = u ∨ v = σ u := by
    intro u hu
    have hu' : σ u = τ u := by by_contra h; exact hu ((memD u).mpr h)
    have hsu : σ u ∉ D := fun h => hu (hDσ' u h)
    have hsu' : σ (σ u) = τ (σ u) := by by_contra h; exact hsu ((memD _).mpr h)
    have step : ∀ w x, (w = u ∨ w = σ u) → G.Adj w x → (x = u ∨ x = σ u) := by
      intro w x hw hwx
      rcases ((hG w x).mp hwx).2 with hx | hx
      · rcases hw with hw | hw
        · right; rw [hx, hw]
        · left; rw [hx, hw, hσ]
      · rcases hw with hw | hw
        · right; rw [hx, hw, hu']
        · left; rw [hx, hw, ← hsu', hσ]
    have key : ∀ a b (p : G.Walk a b), (a = u ∨ a = σ u) → (b = u ∨ b = σ u) := by
      intro a b p
      induction p with
      | nil => exact id
      | cons h _ ih => exact fun ha => ih (step _ _ ha h)
    intro v ⟨p⟩
    exact key u v p (Or.inl rfl)
  have hadjσ : ∀ u, G.Adj u (σ u) := fun u => (hG u (σ u)).mpr ⟨(hσf u).symm, Or.inl rfl⟩
  have hadjτ : ∀ u, G.Adj u (τ u) := fun u => (hG u (τ u)).mpr ⟨(hτf u).symm, Or.inr rfl⟩
  set f := G.connectedComponentMk with hf
  have hfeq : ∀ u v, f u = f v ↔ G.Reachable u v := fun u v => SimpleGraph.ConnectedComponent.eq
  set I := D.image f with hI
  set O := Dc.image f with hO
  have hdisj : Disjoint I O := by
    rw [disjoint_left]
    intro c hcI hcO
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hcI
    obtain ⟨v, hv, hvu⟩ := mem_image.mp hcO
    have hr : G.Reachable v u := (hfeq v u).mp hvu
    have := (hreachD v u hr).mpr hu
    rw [memD] at this
    exact this ((memDc v).mp hv)
  -- number of components
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hcomp : Nat.card G.ConnectedComponent = I.card + O.card := by
    rw [Nat.card_eq_fintype_card, ← card_union_of_disjoint hdisj, hI, hO, ← image_union]
    have hDD : D ∪ Dc = univ := by
      ext u; simp only [mem_union, memD, memDc, mem_univ, iff_true]; tauto
    rw [hDD]
    rw [image_univ_of_surjective]
    · rfl
    · intro c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | h v => exact ⟨v, rfl⟩
  -- fibres outside D have two points
  have hO2 : Dc.card = 2 * O.card := by
    rw [card_eq_sum_card_fiberwise (f := f) (t := O) (fun u hu => mem_image_of_mem f hu)]
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro c hc
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hc
    have huD : u ∉ D := fun h => (memD u).mp h ((memDc u).mp hu)
    have hfib : Dc.filter (fun v => f v = f u) = {u, σ u} := by
      ext v
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨_, hv⟩
        exact hout u huD v ((hfeq u v).mp hv.symm)
      · rintro (h | h)
        · rw [h]; exact ⟨hu, rfl⟩
        · rw [h]
          refine ⟨?_, (hfeq _ _).mpr (hadjσ u).reachable.symm⟩
          have : σ u ∉ D := fun h => huD (hDσ' u h)
          rw [memDc]; by_contra h; exact this ((memD _).mpr h)
    rw [hfib, card_insert_of_notMem (by simp only [mem_singleton]; exact (hσf u).symm),
      card_singleton]
  -- fibres inside D have at least four points
  have hI4 : 4 * I.card ≤ D.card := by
    rw [card_eq_sum_card_fiberwise (f := f) (t := I) (fun u hu => mem_image_of_mem f hu)]
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro c hc
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hc
    have hne := (memD u).mp hu
    have h1 : σ (τ u) ≠ u := by
      intro h; apply hne; have := congrArg σ h; rw [hσ] at this; exact this.symm
    have h2 : σ (τ u) ≠ σ u := by
      intro h; have := congrArg σ h; rw [hσ, hσ] at this; exact hτf u this
    have hsub : ({u, σ u, τ u, σ (τ u)} : Finset (Fin m)) ⊆ D.filter (fun v => f v = f u) := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      simp only [mem_filter]
      rcases hv with h | h | h | h <;> rw [h]
      · exact ⟨hu, rfl⟩
      · exact ⟨hDσ _ hu, (hfeq _ _).mpr (hadjσ _).reachable.symm⟩
      · exact ⟨hDτ _ hu, (hfeq _ _).mpr (hadjτ _).reachable.symm⟩
      · exact ⟨hDσ _ (hDτ _ hu), (hfeq _ _).mpr
          ((hadjτ _).reachable.trans (hadjσ _).reachable).symm⟩
    have hc4 : ({u, σ u, τ u, σ (τ u)} : Finset (Fin m)).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp only [mem_singleton]; exact (hσf (τ u)).symm
      · simp only [mem_insert, mem_singleton, not_or]; exact ⟨hne, h2.symm⟩
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨(hσf u).symm, (hτf u).symm, h1.symm⟩
    rw [← hc4]
    exact card_le_card hsub
  -- D is nonempty
  have hm : D.card + Dc.card = m := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
      (fun u => σ u ≠ τ u)
    simpa [hD, hDc] using this
  have hIpos : 1 ≤ I.card := by
    by_contra h
    push Not at h
    have hI0 : I.card = 0 := by omega
    have : D = ∅ := by
      rw [hI, card_eq_zero, image_eq_empty] at hI0
      exact hI0
    rw [this, card_empty] at hm
    omega
  omega
