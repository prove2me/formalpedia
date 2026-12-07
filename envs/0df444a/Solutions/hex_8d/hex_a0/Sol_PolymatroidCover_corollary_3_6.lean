-- Prove2me | solution 1 for PolymatroidCover.corollary_3_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:46:13.036484+00:00
-- url     : https://prove2.me/submissions/00ee4310-8974-4031-8032-3d3dd37c7561

import Mathlib
import Definitions.hex_13.hex_d6.Def_PolymatroidCover_IsPolymatroid
import Definitions.hex_31.hex_71.Def_PolymatroidCover_IsValidColoring
import Definitions.hex_8d.hex_34.Def_PolymatroidCover_IsValidSeq
import Definitions.hex_38.hex_45.Def_PolymatroidCover_collapseColoring

open PolymatroidCover

theorem pc36_mem_foldr {n : ℕ} (l : List (Finset (Fin n))) (a : Fin n) :
    a ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, a ∈ s := by
  induction l with
  | nil => simp
  | cons s l ih => simp [ih]

theorem pc36_insert_le {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (e : Fin n) (Y : Finset (Fin n)) : f (insert e Y) ≤ f Y + f {e} := by
  have := hf.2.2 Y {e}
  rw [Finset.union_comm, ← Finset.insert_eq] at this
  omega

theorem pc36_subadd {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (W Z : Finset (Fin n)) : f (W ∪ Z) ≤ f W + ∑ e ∈ Z, f {e} := by
  induction Z using Finset.induction_on with
  | empty => simp
  | insert e Z he ih =>
    rw [Finset.sum_insert he, Finset.union_insert]
    have := pc36_insert_le f hf e (W ∪ Z)
    omega

theorem pc36_marg_anti {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (a : Fin n) (Y V : Finset (Fin n)) (hYV : Y ⊆ V) :
    marg f {a} V ≤ marg f {a} Y := by
  unfold marg
  have h1 := hf.2.2 ({a} ∪ Y) V
  have h2 : f Y ≤ f (({a} ∪ Y) ∩ V) :=
    hf.2.1 _ _ (fun x hx => Finset.mem_inter.2 ⟨Finset.mem_union_right _ hx, hYV hx⟩)
  have h3 : ({a} ∪ Y) ∪ V = {a} ∪ V := by
    rw [Finset.union_assoc, Finset.union_eq_right.2 hYV]
  rw [h3] at h1
  omega

theorem pc36_marg_le {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (a : Fin n) (Y : Finset (Fin n)) : marg f {a} Y ≤ f {a} := by
  unfold marg
  have := pc36_insert_le f hf a Y
  rw [← Finset.insert_eq]
  omega

theorem pc36_mem_blockSet {n k : ℕ} (T : List (Layer n k)) (j : Fin k) (x : Layer n k)
    (hx : x ∈ T) (hc : x.color = j) (a : Fin n) (ha : a ∈ x.block) : a ∈ blockSet T j := by
  unfold blockSet
  rw [pc36_mem_foldr]
  exact ⟨x.block, List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by simp [hc]⟩, rfl⟩, ha⟩

theorem pc36_lemma_3_5 {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f) (hloop : ∀ e : Fin n, 0 < f {e})
    (S : Finset (Fin n)) (col : Fin k → Finset (Fin n)) (hcol : IsValidColoring f S col)
    (h : Fin n) (hh : h ∉ S)
    (T : List (Layer n k)) (hT : IsValidSeq f h col T)
    (a : Fin n) (j : Fin k) (hpair : IsAddingPair f h T a j) (hR : IsBlockingSet f col T a j ∅) :
    marg f {a} (addSet T j ∪ col j) = (f {a} : ℤ) := by
  set W := addSet T j ∪ blockSet T j with hW
  set D := col j \ blockSet T j with hD
  have hloopa := hloop a
  have haW : a ∉ W := by
    intro ha
    have := hpair.2
    unfold marg at this
    rw [← hW, Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 ha)] at this
    omega
  have haS : a ∉ col j := by
    intro ha
    rcases hpair.1 with hb | rfl
    · unfold blockUnion at hb
      rw [pc36_mem_foldr] at hb
      obtain ⟨s, hs, has⟩ := hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
      have hsub := (hT t ht).2.1.1 has
      rw [Finset.mem_sdiff] at hsub
      by_cases hc : (T[t]'ht).color = j
      · exact haW (Finset.mem_union_right _
          (pc36_mem_blockSet T j _ (List.getElem_mem ht) hc a has))
      · exact Finset.disjoint_left.1 (hcol.1 _ _ hc) hsub.1 ha
    · apply hh
      rw [← hcol.2.1]
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, ha⟩
  set V := D ∪ W with hV
  have haV : a ∉ V := by
    rw [hV, Finset.mem_union, not_or]
    exact ⟨fun h' => haS (Finset.mem_sdiff.1 h').1, haW⟩
  have hWV : W ⊆ V := Finset.subset_union_right
  -- minimizer inequality at X = D
  have hmin := hR.2.1 D (subset_refl _)
  simp only [deficCond, defic, Finset.empty_union] at hmin
  have e1 : D ∪ insert a W = insert a V := by
    rw [hV, Finset.union_insert]
  rw [e1, sub_self] at hmin
  rw [Finset.sum_insert haV, Finset.sum_insert haW] at hmin
  have hpa := hpair.2
  unfold marg at hpa
  rw [← hW, ← Finset.insert_eq] at hpa
  have hsub := pc36_subadd f hf W (V \ W)
  rw [Finset.union_sdiff_of_subset hWV] at hsub
  have hsum := Finset.sum_sdiff hWV (f := fun e => (f {e} : ℤ))
  have hsub' : (f V : ℤ) ≤ f W + ∑ e ∈ V \ W, (f {e} : ℤ) := by exact_mod_cast hsub
  have hmV : marg f {a} V = f {a} := by
    have := pc36_marg_le f hf a V
    unfold marg at this ⊢
    rw [← Finset.insert_eq] at this ⊢
    linarith
  have hYV : addSet T j ∪ col j ⊆ V := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ hx)
    · by_cases hb : x ∈ blockSet T j
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ hb)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, hb⟩)
  have := pc36_marg_anti f hf a _ _ hYV
  have := pc36_marg_le f hf a (addSet T j ∪ col j)
  linarith

theorem pc36_indep_subset {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (I J : Finset (Fin n)) (hI : IsIndep f I) (hJI : J ⊆ I) : IsIndep f J := by
  unfold IsIndep at hI ⊢
  have h1 := pc36_subadd f hf J (I \ J)
  rw [Finset.union_sdiff_of_subset hJI] at h1
  have h2 := pc36_subadd f hf ∅ J
  rw [Finset.empty_union, hf.1] at h2
  have h3 := Finset.sum_sdiff hJI (f := fun e => f {e})
  omega

theorem pc36_valid {n k : ℕ} (f : Finset (Fin n) → ℕ) (S : Finset (Fin n))
    (col col' : Fin k → Finset (Fin n)) (hcol : IsValidColoring f S col) (a : Fin n) (j : Fin k)
    (hmem : ∀ r x, x ∈ col' r ↔ (x = a ∧ r = j) ∨ (x ≠ a ∧ x ∈ col r))
    (hind : ∀ r, IsIndep f (col' r)) : IsValidColoring f (insert a S) col' := by
  refine ⟨fun r s hrs => Finset.disjoint_left.2 fun x hx hx' => ?_, ?_, hind⟩
  · rw [hmem] at hx hx'
    rcases hx with ⟨rfl, rfl⟩ | ⟨hxa, hx⟩
    · rcases hx' with ⟨-, rfl⟩ | ⟨hxa, -⟩
      · exact hrs rfl
      · exact hxa rfl
    · rcases hx' with ⟨h', -⟩ | ⟨-, hx'⟩
      · exact hxa h'
      · exact Finset.disjoint_left.1 (hcol.1 r s hrs) hx hx'
  · ext x
    rw [← hcol.2.1, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_biUnion]
    simp only [Finset.mem_univ, true_and, hmem]
    constructor
    · rintro ⟨r, ⟨rfl, -⟩ | ⟨-, hx⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨r, hx⟩
    · rintro (rfl | ⟨r, hx⟩)
      · exact ⟨j, Or.inl ⟨rfl, rfl⟩⟩
      · by_cases hxa : x = a
        · exact ⟨j, Or.inl ⟨hxa, rfl⟩⟩
        · exact ⟨r, Or.inr ⟨hxa, hx⟩⟩

theorem solution {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f) (hloop : ∀ e : Fin n, 0 < f {e})
    (S : Finset (Fin n)) (col : Fin k → Finset (Fin n)) (hcol : IsValidColoring f S col)
    (h : Fin n) (hh : h ∉ S)
    (T : List (Layer n k)) (hT : IsValidSeq f h col T)
    (a : Fin n) (j : Fin k) (hpair : IsAddingPair f h T a j) (hR : IsBlockingSet f col T a j ∅) :
    (a = h → IsValidColoring f (insert h S) (addColoring col h j)) ∧
      (a ≠ h → ∀ (i' : ℕ) (hi' : i' < T.length), a ∈ (T[i']'hi').block →
        IsValidColoring f S (collapseColoring col a j (T[i']'hi').color)) := by
  have h35 := pc36_lemma_3_5 f hf hloop S col hcol h hh T hT a j hpair hR
  have hmC : marg f {a} (col j) = f {a} := by
    have := pc36_marg_anti f hf a (col j) (addSet T j ∪ col j) Finset.subset_union_right
    have := pc36_marg_le f hf a (col j)
    linarith
  have hloopa := hloop a
  have haC : a ∉ col j := by
    intro ha
    unfold marg at hmC
    rw [Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 ha)] at hmC
    omega
  have hinsC : IsIndep f (insert a (col j)) := by
    have hj := hcol.2.2 j
    unfold IsIndep at hj ⊢
    unfold marg at hmC
    rw [← Finset.insert_eq] at hmC
    rw [Finset.sum_insert haC]
    omega
  have hinS : ∀ r, a ∈ col r → a ∈ S := fun r har => by
    rw [← hcol.2.1]; exact Finset.mem_biUnion.2 ⟨r, Finset.mem_univ _, har⟩
  refine ⟨fun hah => ?_, fun hah i' hi' ha => ?_⟩
  · subst hah
    refine pc36_valid f S col _ hcol a j (fun r x => ?_) (fun r => ?_)
    · unfold addColoring
      split_ifs with hr
      · subst hr
        rw [Finset.mem_insert]
        constructor
        · rintro (rfl | hx)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨fun hxa => haC (hxa ▸ hx), hx⟩
        · rintro (⟨rfl, -⟩ | ⟨-, hx⟩)
          · exact Or.inl rfl
          · exact Or.inr hx
      · constructor
        · intro hx
          exact Or.inr ⟨fun hxa => hh (hinS r (hxa ▸ hx)), hx⟩
        · rintro (⟨-, hrj⟩ | ⟨-, hx⟩)
          · exact absurd hrj hr
          · exact hx
    · unfold addColoring
      split_ifs with hr
      · exact hinsC
      · exact hcol.2.2 r
  · set j' := (T[i']'hi').color with hj'
    have haj' : a ∈ col j' := (Finset.mem_sdiff.1 ((hT i' hi').2.1.1 ha)).1
    have hjj' : j ≠ j' := fun e => haC (e ▸ haj')
    have haS : a ∈ S := hinS j' haj'
    have hnot : ∀ r, r ≠ j' → a ∉ col r := fun r hr har =>
      Finset.disjoint_left.1 (hcol.1 r j' hr) har haj'
    have := pc36_valid f S col (collapseColoring col a j j') hcol a j (fun r x => ?_) (fun r => ?_)
    · rwa [Finset.insert_eq_of_mem haS] at this
    · unfold collapseColoring
      split_ifs with hr hr'
      · subst hr
        rw [Finset.mem_insert]
        constructor
        · rintro (rfl | hx)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨fun hxa => haC (hxa ▸ hx), hx⟩
        · rintro (⟨rfl, -⟩ | ⟨-, hx⟩)
          · exact Or.inl rfl
          · exact Or.inr hx
      · subst hr'
        rw [Finset.mem_erase]
        constructor
        · rintro ⟨hxa, hx⟩
          exact Or.inr ⟨hxa, hx⟩
        · rintro (⟨-, hrj⟩ | h')
          · exact absurd hrj hr
          · exact h'
      · constructor
        · intro hx
          exact Or.inr ⟨fun hxa => hnot r hr' (hxa ▸ hx), hx⟩
        · rintro (⟨-, hrj⟩ | ⟨-, hx⟩)
          · exact absurd hrj hr
          · exact hx
    · unfold collapseColoring
      split_ifs with hr hr'
      · exact hinsC
      · exact pc36_indep_subset f hf _ _ (hcol.2.2 j') (Finset.erase_subset _ _)
      · exact hcol.2.2 r
