-- Prove2me | solution 1 for IdentifyControl.theorem_5_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:21:05.557822+00:00
-- url     : https://prove2.me/submissions/5617676e-0634-4f6d-acae-e01cc92abc3d

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_74.hex_e8.Def_IdentifyControl_Polymatroid
import Theorems.hex_f0.hex_92.Thm_IdentifyControl_theorem_3_5

set_option autoImplicit false

open IdentifyControl

namespace T53

variable {E : Type} [Fintype E] [DecidableEq E]

noncomputable def chi (B : Set E) : E → ℝ := fun e => open Classical in if e ∈ B then 1 else 0

lemma basesX_eq (M : Matroid E) : basesX M = {x | ∃ B, M.IsBase B ∧ x = chi B} := rfl

lemma chi_mem {B : Set E} {e : E} (h : e ∈ B) : chi B e = 1 := by
  classical
  simp [chi, h]

lemma chi_not_mem {B : Set E} {e : E} (h : e ∉ B) : chi B e = 0 := by
  classical
  simp [chi, h]

lemma chi_ne {B B' : Set E} {e : E} : chi B e ≠ chi B' e ↔ (e ∈ B ↔ e ∉ B') := by
  by_cases h1 : e ∈ B <;> by_cases h2 : e ∈ B' <;>
    simp [h1, h2, chi_mem, chi_not_mem]

lemma exists_mem_diff (M : Matroid E) {B B' : Set E} (hB : M.IsBase B) (hB' : M.IsBase B')
    (hne : B ≠ B') : ∃ e, e ∈ B' ∧ e ∉ B := by
  by_contra h
  push_neg at h
  exact hne (hB'.eq_of_subset_isBase hB h).symm

/-- the identifying condition for bases, in terms of base pairs -/
lemma ident_iff (M : Matroid E) (S : Finset E) :
    IsIdentifying (basesX M) S ↔
      ∀ B B', M.IsBase B → M.IsBase B' → B ≠ B' → ∃ e ∈ S, (e ∈ B ↔ e ∉ B') := by
  rw [basesX_eq]
  constructor
  · intro h B B' hB hB' hne
    obtain ⟨e, he, hx⟩ := h (chi B) ⟨B, hB, rfl⟩ (chi B') ⟨B', hB', rfl⟩ (fun heq => hne (by
      ext e
      have := congrFun heq e
      by_cases h1 : e ∈ B <;> by_cases h2 : e ∈ B' <;>
        simp_all [chi_mem, chi_not_mem]))
    exact ⟨e, he, chi_ne.1 hx⟩
  · rintro h x ⟨B, hB, rfl⟩ x' ⟨B', hB', rfl⟩ hne
    obtain ⟨e, he, hx⟩ := h B B' hB hB' (fun heq => hne (heq ▸ rfl))
    exact ⟨e, he, chi_ne.2 hx⟩

lemma circ_card_iff (S C : Finset E) :
    ((C.card : ℤ) - 1 ≤ ((S ∩ C).card : ℤ)) ↔ (C \ S).card ≤ 1 := by
  have h := Finset.card_sdiff_add_card_inter C S
  rw [Finset.inter_comm] at h
  omega

lemma two_le_of_mem {T : Finset E} {e f : E} (he : e ∈ T) (hf : f ∈ T) (hef : e ≠ f) :
    2 ≤ T.card := by
  have : ({e, f} : Finset E) ⊆ T := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have := Finset.card_le_card this
  rwa [Finset.card_pair hef] at this

theorem part2 (M : Matroid E) (hM : M.E = Set.univ) (S : Finset E) :
    IsIdentifying (basesX M) S ↔
      ∀ C : Finset E, M.IsCircuit (C : Set E) → (C.card : ℤ) - 1 ≤ ((S ∩ C).card : ℤ) := by
  classical
  rw [ident_iff]
  constructor
  · intro h C hC
    rw [circ_card_iff]
    by_contra hlt
    push_neg at hlt
    obtain ⟨e, he, f, hf, hef⟩ := Finset.one_lt_card.1 hlt
    rw [Finset.mem_sdiff] at he hf
    have hI : M.Indep ((C : Set E) \ {e}) := hC.sdiff_singleton_indep (by exact_mod_cast he.1)
    obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
    have heB : e ∉ B := by
      intro heB
      apply hC.not_indep
      apply hB.indep.subset
      intro x hx
      by_cases hxe : x = e
      · rw [hxe]; exact heB
      · exact hIB ⟨hx, hxe⟩
    have hfB : f ∈ B := hIB ⟨by exact_mod_cast hf.1, by simpa using fun h => hef h.symm⟩
    have hCsub : (C : Set E) ⊆ insert e B := by
      intro x hx
      by_cases hxe : x = e
      · rw [hxe]; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hIB ⟨hx, hxe⟩)
    have hCf := hC.eq_fundCircuit_of_subset hB.indep hCsub
    have hecl : e ∈ M.closure B := by rw [hB.closure_eq, hM]; trivial
    have hfC : f ∈ M.fundCircuit e B := by rw [← hCf]; exact_mod_cast hf.1
    have hind := (hB.indep.mem_fundCircuit_iff hecl heB).1 hfC
    have hB' := hB.exchange_isBase_of_indep' hfB heB hind
    have hne : B ≠ insert e B \ {f} := by
      intro heq
      apply heB
      rw [heq]
      exact ⟨Set.mem_insert _ _, by simpa using hef⟩
    obtain ⟨x, hxS, hx⟩ := h B _ hB hB' hne
    have hxe : x ≠ e := fun h' => he.2 (h' ▸ hxS)
    have hxf : x ≠ f := fun h' => hf.2 (h' ▸ hxS)
    have hmem : x ∈ insert e B \ {f} ↔ x ∈ B := by simp [hxe, hxf]
    rw [hmem] at hx
    exact (iff_not_self hx).elim
  · intro h B B' hB hB' hne
    obtain ⟨e, heB', heB⟩ := exists_mem_diff M hB hB' hne
    have hecl : e ∈ M.closure B := by rw [hB.closure_eq, hM]; trivial
    have hC := hB.indep.fundCircuit_isCircuit hecl heB
    have hCsub := M.fundCircuit_subset_insert e B
    have : ¬ (M.fundCircuit e B ⊆ B') := fun hs => hC.not_indep (hB'.indep.subset hs)
    obtain ⟨f, hfC, hfB'⟩ := Set.not_subset.1 this
    have hfe : f ≠ e := fun h' => hfB' (h' ▸ heB')
    have hfB : f ∈ B := by
      rcases hCsub hfC with h' | h'
      · exact absurd h' hfe
      · exact h'
    by_contra hno
    push_neg at hno
    have heS : e ∉ S := fun hs => by have := hno e hs; tauto
    have hfS : f ∉ S := fun hs => by have := hno f hs; tauto
    let C : Finset E := (M.fundCircuit e B).toFinset
    have hCc : M.IsCircuit (C : Set E) := by simpa [C] using hC
    have h1 := (circ_card_iff S C).1 (h C hCc)
    have h2 : 2 ≤ (C \ S).card :=
      two_le_of_mem (e := e) (f := f) (by simp [C, heS, M.mem_fundCircuit e B])
        (by simp [C, hfS, hfC]) (Ne.symm hfe)
    omega

end T53

open T53

theorem solution {E : Type} [Fintype E] [DecidableEq E] (M : Matroid E)
    (hM : M.E = Set.univ) (S : Finset E) :
    (IsControlling (basesX M) monotoneCosts S ↔ IsIdentifying (basesX M) S) ∧
      (IsIdentifying (basesX M) S ↔
        ∀ C : Finset E, M.IsCircuit (C : Set E) → (C.card : ℤ) - 1 ≤ ((S ∩ C).card : ℤ)) := by
  refine ⟨⟨?_, ?_⟩, part2 M hM S⟩
  · -- controlling ⇒ identifying (Lemma 3.1 with non-degeneracy of monotone costs)
    intro hS
    rw [ident_iff]
    intro B B' hB hB' hne
    by_contra hno
    push_neg at hno
    have hsum : ∀ γ : E → ℝ, ∑ e ∈ S, γ e * chi B e = ∑ e ∈ S, γ e * chi B' e := by
      intro γ
      refine Finset.sum_congr rfl (fun e he => ?_)
      have := hno e he
      by_cases h1 : e ∈ B <;> by_cases h2 : e ∈ B' <;> simp_all [chi_mem, chi_not_mem]
    obtain ⟨e, heB', heB⟩ := exists_mem_diff M hB hB' hne
    have hmono : (fun x : E → ℝ => x e) ∈ (monotoneCosts : Set ((E → ℝ) → ℝ)) := fun x y hxy => hxy e
    have hX : chi B ∈ basesX M := by rw [basesX_eq]; exact ⟨B, hB, rfl⟩
    have hX' : chi B' ∈ basesX M := by rw [basesX_eq]; exact ⟨B', hB', rfl⟩
    obtain ⟨γ, hγ⟩ := hS _ hmono (chi B') hX'
    have h1 := hγ (chi B) hX
    rw [← hsum γ] at h1
    rw [chi_not_mem heB, chi_mem heB'] at h1
    linarith
  · intro hS
    obtain ⟨B, hB⟩ := M.exists_isBase
    have hne : (basesX M).Nonempty := ⟨chi B, by rw [basesX_eq]; exact ⟨B, hB, rfl⟩⟩
    have hbin : IsBinary (basesX M) := by
      intro x hx e
      rw [basesX_eq] at hx
      obtain ⟨B, -, rfl⟩ := hx
      by_cases h : e ∈ B
      · right; exact chi_mem h
      · left; exact chi_not_mem h
    intro c _ xstar hx
    exact theorem_3_5 (basesX M) hne hbin S hS c (Set.mem_univ c) xstar hx
