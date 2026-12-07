-- Prove2me | solution 1 for PolymatroidCover.lemma_3_11
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T16:57:06.057577+00:00
-- url     : https://prove2.me/submissions/2ef5a376-ef78-4321-9d69-67de28ed98d5

import Mathlib
import Definitions.hex_13.hex_d6.Def_PolymatroidCover_IsPolymatroid
import Definitions.hex_31.hex_71.Def_PolymatroidCover_IsValidColoring
import Definitions.hex_8d.hex_34.Def_PolymatroidCover_IsValidSeq
import Definitions.hex_38.hex_45.Def_PolymatroidCover_collapseColoring

open PolymatroidCover

theorem pc311_mem_foldr {n : ℕ} (l : List (Finset (Fin n))) (a : Fin n) :
    a ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, a ∈ s := by
  induction l with
  | nil => simp
  | cons s l ih => simp [ih]

theorem pc311_mem_blockSet {n k : ℕ} (T : List (Layer n k)) (j : Fin k) (x : Layer n k)
    (hx : x ∈ T) (hc : x.color = j) (a : Fin n) (ha : a ∈ x.block) : a ∈ blockSet T j := by
  unfold blockSet
  rw [pc311_mem_foldr]
  exact ⟨x.block, List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by simp [hc]⟩, rfl⟩, ha⟩

theorem pc311_submod {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (Q X Y : Finset (Fin n)) :
    deficCond f (X ∩ Y) Q + deficCond f (X ∪ Y) Q ≤ deficCond f X Q + deficCond f Y Q := by
  unfold deficCond defic
  have h1 : (X ∪ Q) ∩ (Y ∪ Q) = X ∩ Y ∪ Q := by
    ext x; simp only [Finset.mem_inter, Finset.mem_union]; tauto
  have h2 : (X ∪ Q) ∪ (Y ∪ Q) = X ∪ Y ∪ Q := by
    ext x; simp only [Finset.mem_union]; tauto
  have hs := hf.2.2 (X ∪ Q) (Y ∪ Q)
  rw [h1, h2] at hs
  have hsum := Finset.sum_union_inter (s₁ := X ∪ Q) (s₂ := Y ∪ Q) (f := fun e => (f {e} : ℤ))
  rw [h1, h2] at hsum
  have hs' : (f (X ∩ Y ∪ Q) : ℤ) + f (X ∪ Y ∪ Q) ≤ f (X ∪ Q) + f (Y ∪ Q) := by exact_mod_cast hs
  linarith

theorem solution {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f) (hloop : ∀ e : Fin n, 0 < f {e})
    (S : Finset (Fin n)) (col : Fin k → Finset (Fin n)) (hcol : IsValidColoring f S col)
    (h : Fin n) (hh : h ∉ S)
    (T : List (Layer n k)) (hT : IsValidSeq f h col T)
    (a : Fin n) (j : Fin k) (hpair : IsAddingPair f h T a j) (hR : IsBlockingSet f col T a j ∅)
    (hah : a ≠ h) (i' : ℕ) (hi' : i' < T.length) (ha : a ∈ (T[i']'hi').block)
    (R' : Finset (Fin n))
    (hR' : IsBlockingSet f (collapseColoring col a j (T[i']'hi').color) (T.take i')
      (T[i']'hi').add (T[i']'hi').color R') :
    R'.card < (T[i']'hi').block.card := by
  set L := T[i']'hi' with hL
  -- j ≠ c(T^{i'}): otherwise a ∈ B_j and f(a | A_j ∪ B_j) = 0 < f(a)
  have hjj : L.color ≠ j := by
    intro hc
    have hmem : a ∈ addSet T j ∪ blockSet T j :=
      Finset.mem_union_right _ (pc311_mem_blockSet T j L (List.getElem_mem hi') hc a ha)
    have h2 := hpair.2
    unfold marg at h2
    rw [Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 hmem)] at h2
    have := hloop a
    omega
  have hcolj : collapseColoring col a j L.color L.color = (col L.color).erase a := by
    simp [collapseColoring, hjj]
  obtain ⟨-, ⟨hBD, hBmin, -⟩, -⟩ := hT i' hi'
  obtain ⟨hRD, hRmin, hRminl⟩ := hR'
  rw [hcolj] at hRD hRmin
  set g := fun X => deficCond f X (insert L.add (addSet (T.take i') L.color ∪
    blockSet (T.take i') L.color)) with hg
  set D := col L.color \ blockSet (T.take i') L.color with hD
  have hD' : (col L.color).erase a \ blockSet (T.take i') L.color ⊆ D :=
    Finset.sdiff_subset_sdiff (Finset.erase_subset _ _) le_rfl
  have hsm := pc311_submod f hf (insert L.add (addSet (T.take i') L.color ∪
    blockSet (T.take i') L.color)) R' L.block
  have h1 : g L.block ≤ g (R' ∪ L.block) :=
    hBmin _ (Finset.union_subset (hRD.trans hD') hBD)
  have h2 : g R' ≤ g (R' ∩ L.block) :=
    hRmin _ ((Finset.inter_subset_left).trans hRD)
  have heq : R' ∩ L.block = R' :=
    hRminl _ Finset.inter_subset_left (by simp only [hg] at h1 h2 ⊢; linarith)
  have hsub : R' ⊆ L.block.erase a := by
    intro x hx
    have hxB : x ∈ L.block := by
      rw [← heq] at hx; exact (Finset.mem_inter.1 hx).2
    have hxa : x ≠ a := by
      intro hxa
      have := hRD hx
      simp [hxa] at this
    exact Finset.mem_erase.2 ⟨hxa, hxB⟩
  calc R'.card ≤ (L.block.erase a).card := Finset.card_le_card hsub
    _ < L.block.card := Finset.card_erase_lt_of_mem ha
