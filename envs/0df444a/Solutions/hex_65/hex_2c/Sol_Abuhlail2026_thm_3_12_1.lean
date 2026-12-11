-- Prove2me | solution 1 for Abuhlail2026.thm_3_12_1
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T01:32:05.173231+00:00
-- url     : https://prove2.me/submissions/945159c1-173e-4de6-89cb-cf65c0bf2dd3

import Definitions.hex_93.hex_54.Def_Abuhlail2026_Defs
import Mathlib

set_option autoImplicit false

namespace Lane174AbuB

open Abuhlail2026

variable {S : Type*} (R : Demiring S)

theorem sUnion_isIdeal_of_chain {c : Set (Set S)}
    (hc : IsChain (fun x y : Set S => x ⊆ y) c) (hne : ∀ J ∈ c, R.IsIdeal J) (h0 : c.Nonempty) :
    R.IsIdeal (⋃₀ c) := by
  obtain ⟨J0, hJ0⟩ := h0
  have hJ0I : R.IsIdeal J0 := hne J0 hJ0
  refine ⟨hJ0I.1.mono (Set.subset_sUnion_of_mem hJ0), ?_, ?_⟩
  · intro a ha b hb
    obtain ⟨A, hA, haA⟩ := Set.mem_sUnion.mp ha
    obtain ⟨B, hB, hbB⟩ := Set.mem_sUnion.mp hb
    rcases hc.total hA hB with h | h
    · exact Set.mem_sUnion_of_mem ((hne B hB).2.1 a (h haA) b hbB) hB
    · exact Set.mem_sUnion_of_mem ((hne A hA).2.1 a haA b (h hbB)) hA
  · intro s a ha
    obtain ⟨A, hA, haA⟩ := Set.mem_sUnion.mp ha
    have hAIs := hne A hA
    constructor
    · exact Set.mem_sUnion_of_mem (hAIs.2.2 s a haA).1 hA
    · exact Set.mem_sUnion_of_mem (hAIs.2.2 s a haA).2 hA

theorem sUnion_isSubtractive_of_chain {c : Set (Set S)}
    (hc : IsChain (fun x y : Set S => x ⊆ y) c) (hne : ∀ J ∈ c, R.IsSubtractive J) (h0 : c.Nonempty) :
    R.IsSubtractive (⋃₀ c) := by
  obtain ⟨J0, hJ0⟩ := h0
  have hJ0S : R.IsSubtractive J0 := hne J0 hJ0
  refine ⟨hJ0S.1.mono (Set.subset_sUnion_of_mem hJ0), ?_⟩
  intro s hs
  obtain ⟨a, ha, a', ha', hh⟩ := hs
  obtain ⟨A, hA, haA⟩ := Set.mem_sUnion.mp ha
  obtain ⟨B, hB, ha'B⟩ := Set.mem_sUnion.mp ha'
  rcases hc.total hA hB with h | h
  · have hsB : s ∈ B := (hne B hB).2 ⟨a, h haA, a', ha'B, hh⟩
    exact Set.mem_sUnion_of_mem hsB hB
  · have hsA : s ∈ A := (hne A hA).2 ⟨a, haA, a', h ha'B, hh⟩
    exact Set.mem_sUnion_of_mem hsA hA

theorem exists_maximal_in_family (Q : Set S → Prop) (I : Set S)
    (hQI : Q I)
    (hunion : ∀ c : Set (Set S), IsChain (fun x y : Set S => x ⊆ y) c → c.Nonempty →
      (∀ J ∈ c, Q J) → Q (⋃₀ c)) :
    ∃ m, Q m ∧ (∀ K, Q K → m ⊆ K → K = m) ∧ I ⊆ m := by
  classical
  let T : Type _ := {J : Set S // Q J ∧ I ⊆ J}
  let r : T → T → Prop := fun a b => (a : Set S) ⊆ (b : Set S)
  have hbound : ∀ c : Set T, IsChain r c → ∃ ub : T, ∀ a ∈ c, r a ub := by
    intro c hc
    by_cases hc0 : c.Nonempty
    · obtain ⟨x0, hx0⟩ := hc0
      have hchain_img : IsChain (fun x y : Set S => x ⊆ y) (Subtype.val '' c) := by
        intro A hA B hB hne
        obtain ⟨a, hac, rfl⟩ := hA
        obtain ⟨b, hbc, rfl⟩ := hB
        have hab : (a : Set S) ≠ (b : Set S) := hne
        have hne' : a ≠ b := fun h => hab (by rw [h])
        rcases hc hac hbc hne' with h | h
        · exact Or.inl h
        · exact Or.inr h
      refine ⟨⟨⋃₀ (Subtype.val '' c), ?_, ?_⟩, ?_⟩
      · refine hunion _ hchain_img ⟨(x0 : Set S), Set.mem_image_of_mem _ hx0⟩ ?_
        rintro J ⟨y, hy, rfl⟩
        exact y.2.1
      · intro x hx
        have hxmem : x ∈ (x0 : Set S) := x0.2.2 hx
        exact Set.mem_sUnion_of_mem hxmem (Set.mem_image_of_mem _ hx0)
      · intro a ha
        exact Set.subset_sUnion_of_mem (Set.mem_image_of_mem _ ha)
    · exact ⟨⟨I, hQI, Set.Subset.rfl⟩, by intro a ha; exact absurd ⟨a, ha⟩ hc0⟩
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded hbound
    (fun hab hbc x hx => hbc (hab hx))
  obtain ⟨m, hmQ, hIm⟩ := m
  refine ⟨m, hmQ, ?_, hIm⟩
  intro K hKQ hmK
  have h := hm ⟨K, hKQ, hIm.trans hmK⟩ hmK
  exact Set.Subset.antisymm h hmK

theorem thm_3_12_1_proof (hu : R.IsUnital) :
    R.IsCoatomic ∧ R.IsKCoatomic := by
  obtain ⟨e, he⟩ := hu
  have heno : ∀ J, R.IsIdeal J → J ≠ Set.univ → e ∉ J := by
    intro J hJ hJne heJ
    apply hJne
    apply Set.eq_univ_of_forall
    intro x
    have := (hJ.2.2 x e heJ).2
    rwa [(he x).1] at this
  have henoK : ∀ J, R.IsKIdeal J → J ≠ Set.univ → e ∉ J :=
    fun J hJ => heno J hJ.1
  constructor
  · intro I hI hIne
    have heI : e ∉ I := heno I hI hIne
    obtain ⟨m, hmQ, hmmax, hIm⟩ := exists_maximal_in_family
      (fun J => R.IsIdeal J ∧ J ≠ Set.univ) I ⟨hI, hIne⟩ (by
        intro c hc hne hmem
        have hne' : c.Nonempty := hne
        have hIu : R.IsIdeal (⋃₀ c) :=
          sUnion_isIdeal_of_chain R hc (fun J hJ => (hmem J hJ).1) hne'
        refine ⟨hIu, ?_⟩
        intro huniv
        have hec : e ∈ ⋃₀ c := huniv.symm ▸ Set.mem_univ e
        obtain ⟨J, hJc, heJ⟩ := Set.mem_sUnion.mp hec
        exact (heno J (hmem J hJc).1 (hmem J hJc).2) heJ)
    refine ⟨m, ⟨hmQ.1, hmQ.2, ?_⟩, hIm⟩
    intro K hKI hmK
    by_cases hKuniv : K = Set.univ
    · exact Or.inr hKuniv
    · exact Or.inl (hmmax K ⟨hKI, hKuniv⟩ hmK)
  · intro I hI hIne
    have heI : e ∉ I := henoK I hI hIne
    obtain ⟨m, hmQ, hmmax, hIm⟩ := exists_maximal_in_family
      (fun J => R.IsKIdeal J ∧ J ≠ Set.univ) I ⟨hI, hIne⟩ (by
        intro c hc hne hmem
        have hIu : R.IsIdeal (⋃₀ c) :=
          sUnion_isIdeal_of_chain R hc (fun J hJ => (hmem J hJ).1.1) hne
        have hSu : R.IsSubtractive (⋃₀ c) :=
          sUnion_isSubtractive_of_chain R hc (fun J hJ => (hmem J hJ).1.2) hne
        refine ⟨⟨hIu, hSu⟩, ?_⟩
        intro huniv
        have hec : e ∈ ⋃₀ c := huniv.symm ▸ Set.mem_univ e
        obtain ⟨J, hJc, heJ⟩ := Set.mem_sUnion.mp hec
        exact (henoK J (hmem J hJc).1 (hmem J hJc).2) heJ)
    refine ⟨m, ⟨hmQ.1, hmQ.2, ?_⟩, hIm⟩
    intro K hKI hmK
    by_cases hKuniv : K = Set.univ
    · exact Or.inr hKuniv
    · exact Or.inl (hmmax K ⟨hKI, hKuniv⟩ hmK)

theorem solution (hu : R.IsUnital) :
    R.IsCoatomic ∧ R.IsKCoatomic := thm_3_12_1_proof R hu

end Lane174AbuB

theorem solution {S : Type*} (R : Abuhlail2026.Demiring S) (hu : R.IsUnital) :
    R.IsCoatomic ∧ R.IsKCoatomic :=
  Lane174AbuB.solution R hu
