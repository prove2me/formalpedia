-- Prove2me | solution 1 for PolymatroidCover.claim_3_9
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T12:27:44.954138+00:00
-- url     : https://prove2.me/submissions/141cb18e-2b68-44cc-b7fc-9fc97e3d6ebf

import Mathlib
import Definitions.hex_13.hex_d6.Def_PolymatroidCover_IsPolymatroid
import Definitions.hex_31.hex_71.Def_PolymatroidCover_IsValidColoring
import Definitions.hex_8d.hex_34.Def_PolymatroidCover_IsValidSeq

open PolymatroidCover

theorem pc39_mem_foldr {n : ℕ} (l : List (Finset (Fin n))) (a : Fin n) :
    a ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, a ∈ s := by
  induction l with
  | nil => simp
  | cons s l ih => simp [ih]

theorem pc39_insert_le {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (e : Fin n) (Y : Finset (Fin n)) : f (insert e Y) ≤ f Y + f {e} := by
  have := hf.2.2 Y {e}
  rw [Finset.union_comm, ← Finset.insert_eq] at this
  omega

theorem pc39_subadd {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (W Z : Finset (Fin n)) : f (W ∪ Z) ≤ f W + ∑ e ∈ Z, f {e} := by
  induction Z using Finset.induction_on with
  | empty => simp
  | insert e Z he ih =>
    rw [Finset.sum_insert he, Finset.union_insert]
    have := pc39_insert_le f hf e (W ∪ Z)
    omega

theorem pc39_marg_anti {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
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

theorem pc39_marg_le {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (a : Fin n) (Y : Finset (Fin n)) : marg f {a} Y ≤ f {a} := by
  unfold marg
  have := pc39_insert_le f hf a Y
  rw [← Finset.insert_eq]
  omega

theorem pc39_mem_blockSet {n k : ℕ} (T : List (Layer n k)) (j : Fin k) (x : Layer n k)
    (hx : x ∈ T) (hc : x.color = j) (a : Fin n) (ha : a ∈ x.block) : a ∈ blockSet T j := by
  unfold blockSet
  rw [pc39_mem_foldr]
  exact ⟨x.block, List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by simp [hc]⟩, rfl⟩, ha⟩

theorem pc39_lemma_3_5 {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f) (hloop : ∀ e : Fin n, 0 < f {e})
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
      rw [pc39_mem_foldr] at hb
      obtain ⟨s, hs, has⟩ := hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
      have hsub := (hT t ht).2.1.1 has
      rw [Finset.mem_sdiff] at hsub
      by_cases hc : (T[t]'ht).color = j
      · exact haW (Finset.mem_union_right _
          (pc39_mem_blockSet T j _ (List.getElem_mem ht) hc a has))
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
  have hsub := pc39_subadd f hf W (V \ W)
  rw [Finset.union_sdiff_of_subset hWV] at hsub
  have hsum := Finset.sum_sdiff hWV (f := fun e => (f {e} : ℤ))
  have hsub' : (f V : ℤ) ≤ f W + ∑ e ∈ V \ W, (f {e} : ℤ) := by exact_mod_cast hsub
  have hmV : marg f {a} V = f {a} := by
    have := pc39_marg_le f hf a V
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
  have := pc39_marg_anti f hf a _ _ hYV
  have := pc39_marg_le f hf a (addSet T j ∪ col j)
  linarith


theorem pc39_addSet_snoc {n k : ℕ} (L : List (Layer n k)) (x : Layer n k) (j : Fin k) :
    addSet (L ++ [x]) j = if x.color = j then insert x.add (addSet L j) else addSet L j := by
  unfold addSet
  by_cases hc : x.color = j
  · ext y; simp [List.filter_append, hc]
  · simp [List.filter_append, hc]

theorem pc39_addSet_take {n k : ℕ} (T : List (Layer n k)) (m : ℕ) (j : Fin k) :
    addSet (T.take m) j ⊆ addSet T j := by
  intro y hy
  unfold addSet at hy ⊢
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hy ⊢
  obtain ⟨x, ⟨hx, hc⟩, rfl⟩ := hy
  exact ⟨x, ⟨List.mem_of_mem_take hx, hc⟩, rfl⟩

theorem pc39_blockSet_take {n k : ℕ} (f : Finset (Fin n) → ℕ) (h : Fin n)
    (col : Fin k → Finset (Fin n)) (T : List (Layer n k)) (hT : IsValidSeq f h col T)
    (m : ℕ) (j : Fin k) : blockSet (T.take m) j ⊆ col j := by
  intro y hy
  unfold blockSet at hy
  rw [pc39_mem_foldr] at hy
  obtain ⟨s, hs, hys⟩ := hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
  obtain ⟨hxT, hc⟩ := List.mem_filter.1 hx
  obtain ⟨s, hs', rfl⟩ := List.getElem_of_mem (List.mem_of_mem_take hxT)
  have := (hT s hs').2.1.1 hys
  simp only [decide_eq_true_eq] at hc
  rw [hc] at this
  exact (Finset.mem_sdiff.1 this).1

theorem pc39_defic_insert {n : ℕ} (f : Finset (Fin n) → ℕ) (hloop : ∀ e : Fin n, 0 < f {e})
    (a : Fin n) (Z : Finset (Fin n)) (hm : marg f {a} Z = (f {a} : ℤ)) :
    a ∉ Z ∧ defic f (insert a Z) = defic f Z := by
  have haZ : a ∉ Z := by
    intro ha
    unfold marg at hm
    rw [Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 ha)] at hm
    have := hloop a
    omega
  refine ⟨haZ, ?_⟩
  unfold marg at hm
  rw [← Finset.insert_eq] at hm
  unfold defic
  rw [Finset.sum_insert haZ]
  linarith

theorem solution {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f) (hloop : ∀ e : Fin n, 0 < f {e})
    (S : Finset (Fin n)) (col : Fin k → Finset (Fin n)) (hcol : IsValidColoring f S col)
    (h : Fin n) (hh : h ∉ S)
    (T : List (Layer n k)) (hT : IsValidSeq f h col T)
    (a : Fin n) (j : Fin k) (hpair : IsAddingPair f h T a j) (hR : IsBlockingSet f col T a j ∅)
    (hah : a ≠ h) (i' : ℕ) (hi' : i' < T.length) (ha : a ∈ (T[i']'hi').block) :
    ∀ (t : ℕ) (ht : t < i'), (T[t]'(ht.trans hi')).color = j →
      IsMinimalMinimizer
        (fun X => deficCond f X (addSet (T.take (t + 1)) j ∪ blockSet (T.take t) j))
        (insert a (col j) \ blockSet (T.take t) j)
        (T[t]'(ht.trans hi')).block := by
  intro t ht hc
  have htT : t < T.length := ht.trans hi'
  have h35 := pc39_lemma_3_5 f hf hloop S col hcol h hh T hT a j hpair hR
  obtain ⟨-, hB, -⟩ := hT t htT
  have htake : T.take (t + 1) = T.take t ++ [T[t]'htT] := by
    rw [List.take_add_one, List.getElem?_eq_getElem htT]; rfl
  have hC : insert (T[t]'htT).add (addSet (T.take t) (T[t]'htT).color ∪
      blockSet (T.take t) (T[t]'htT).color) =
      addSet (T.take (t + 1)) j ∪ blockSet (T.take t) j := by
    rw [htake, pc39_addSet_snoc, if_pos hc, hc, Finset.insert_union]
  unfold IsBlockingSet at hB
  rw [hC, hc] at hB
  set C := addSet (T.take (t + 1)) j ∪ blockSet (T.take t) j with hCdef
  set B := blockSet (T.take t) j
  obtain ⟨hRD, hmin, hminl⟩ := hB
  refine ⟨hRD.trans (Finset.sdiff_subset_sdiff (Finset.subset_insert _ _) le_rfl), ?_, hminl⟩
  intro X hX
  have hY : X.erase a ⊆ col j \ B := by
    intro y hy
    obtain ⟨hya, hyX⟩ := Finset.mem_erase.1 hy
    obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.1 (hX hyX)
    exact Finset.mem_sdiff.2 ⟨(Finset.mem_insert.1 hy1).resolve_left hya, hy2⟩
  have h1 := hmin _ hY
  by_cases haX : a ∈ X
  · have hsub : X.erase a ∪ C ⊆ addSet T j ∪ col j := by
      intro y hy
      rcases Finset.mem_union.1 hy with hy | hy
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.1 (hY hy)).1
      · rcases Finset.mem_union.1 hy with hy | hy
        · exact Finset.mem_union_left _ (pc39_addSet_take T _ j hy)
        · exact Finset.mem_union_right _ (pc39_blockSet_take f h col T hT t j hy)
    have hm : marg f {a} (X.erase a ∪ C) = (f {a} : ℤ) :=
      le_antisymm (pc39_marg_le f hf a _) (h35 ▸ pc39_marg_anti f hf a _ _ hsub)
    have hd := (pc39_defic_insert f hloop a _ hm).2
    have hXe : X ∪ C = insert a (X.erase a ∪ C) := by
      rw [← Finset.insert_union, Finset.insert_erase haX]
    simp only [deficCond] at h1 ⊢
    rw [hXe, hd]
    exact h1
  · rwa [Finset.erase_eq_of_notMem haX] at h1
