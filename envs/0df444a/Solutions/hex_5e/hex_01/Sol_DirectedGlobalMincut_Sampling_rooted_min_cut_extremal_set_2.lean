-- Prove2me | solution 2 for DirectedGlobalMincut.Sampling.rooted_min_cut_extremal_set
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:30:18.287159+00:00
-- url     : https://prove2.me/submissions/4f44bbdd-3a84-4144-81b0-2b58214242a7

import Mathlib
import Theorems.hex_6e.hex_88.Thm_DirectedGlobalMincut_Sampling_rooted_min_cuts_lattice

open Classical
open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (X : Finset (Fin n)) (hX : X.Nonempty) (hex : ∃ S, IsRootedMinimum G w r S ∧ X ⊆ S) :
    ∃ S₀ S₁, IsRootedMinimum G w r S₀ ∧ X ⊆ S₀ ∧ IsRootedMinimum G w r S₁ ∧ X ⊆ S₁ ∧
      ∀ S, IsRootedMinimum G w r S → X ⊆ S → S₀ ⊆ S ∧ S ⊆ S₁ := by
  obtain ⟨v, hvX⟩ := hX
  set C := Finset.univ.filter
    (fun S : Finset (Fin n) => IsRootedMinimum G w r S ∧ X ⊆ S) with hC
  let P : Finset (Fin n) → Prop := fun Y => Y = Finset.univ ∨ (IsRootedMinimum G w r Y ∧ X ⊆ Y)
  let Q : Finset (Fin n) → Prop := fun Y => Y = ∅ ∨ (IsRootedMinimum G w r Y ∧ X ⊆ Y)
  have hP : P (C.inf id) := by
    apply Finset.inf_induction
    · exact Or.inl rfl
    · intro a ha b hb
      rcases ha with ha | ha
      · rw [ha]; simpa using hb
      rcases hb with hb | hb
      · rw [hb]; simpa using Or.inr ha
      right
      have hv : v ∈ a ∩ b := Finset.mem_inter.2 ⟨ha.2 hvX, hb.2 hvX⟩
      exact ⟨(rooted_min_cuts_lattice G r w hw a b ha.1 hb.1 ⟨v, hv⟩).1,
        Finset.subset_inter ha.2 hb.2⟩
    · intro b hb
      exact Or.inr (Finset.mem_filter.1 hb).2
  have hQ : Q (C.sup id) := by
    apply Finset.sup_induction
    · exact Or.inl rfl
    · intro a ha b hb
      rcases ha with ha | ha
      · rw [ha]; simpa using hb
      rcases hb with hb | hb
      · rw [hb]; simpa using Or.inr ha
      right
      have hv : v ∈ a ∩ b := Finset.mem_inter.2 ⟨ha.2 hvX, hb.2 hvX⟩
      exact ⟨(rooted_min_cuts_lattice G r w hw a b ha.1 hb.1 ⟨v, hv⟩).2,
        ha.2.trans Finset.subset_union_left⟩
    · intro b hb
      exact Or.inr (Finset.mem_filter.1 hb).2
  obtain ⟨S, hS1, hS2⟩ := hex
  have hSC : S ∈ C := Finset.mem_filter.2 ⟨Finset.mem_univ _, hS1, hS2⟩
  have hle : C.inf id ⊆ S := Finset.inf_le (f := id) hSC
  have hge : S ⊆ C.sup id := Finset.le_sup (f := id) hSC
  have hP' : IsRootedMinimum G w r (C.inf id) ∧ X ⊆ C.inf id := by
    rcases hP with hP | hP
    · exfalso; rw [hP] at hle; exact hS1.1.2 (hle (Finset.mem_univ r))
    · exact hP
  have hQ' : IsRootedMinimum G w r (C.sup id) ∧ X ⊆ C.sup id := by
    rcases hQ with hQ | hQ
    · exfalso; rw [hQ] at hge; exact absurd (hge (hS2 hvX)) (Finset.notMem_empty v)
    · exact hQ
  refine ⟨C.inf id, C.sup id, hP'.1, hP'.2, hQ'.1, hQ'.2, fun S' h1 h2 => ?_⟩
  have hS'C : S' ∈ C := Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩
  exact ⟨Finset.inf_le (f := id) hS'C, Finset.le_sup (f := id) hS'C⟩
