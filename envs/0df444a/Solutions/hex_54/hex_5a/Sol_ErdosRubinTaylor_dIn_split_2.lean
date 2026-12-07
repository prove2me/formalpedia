-- Prove2me | solution 2 for ErdosRubinTaylor.dIn_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T02:34:26.907287+00:00
-- url     : https://prove2.me/submissions/3bbb14d6-136b-461a-8259-c2657d4a9048

module
public import Definitions.hex_e3.hex_2f.Def_ChoosabilityLib_ERTBasic
public import Definitions.hex_6c.hex_53.Def_ChoosabilityLib_ERTGallai
public import Theorems.hex_2e.hex_90.Thm_ErdosRubinTaylor_dIn_eq


set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open ErdosRubinTaylor
variable {V : Type*} {G : SimpleGraph V}
variable [Fintype V]
namespace ErdosRubinTaylor
theorem _root_.solution {T A B : Set V} {x : V} (hAB : A ∪ B = T \ {x}) (hdisj : Disjoint A B)
    (hx : x ∈ T) (hnoadj : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    (∀ v ∈ A, dIn G T v = dIn G (insert x A) v) ∧
    (∀ v ∈ B, dIn G T v = dIn G (insert x B) v) ∧
    dIn G T x = dIn G (insert x A) x + dIn G (insert x B) x := by
  classical
  have hmem : ∀ u, u ∈ T ↔ u = x ∨ u ∈ A ∨ u ∈ B := by
    intro u
    constructor
    · intro hu
      by_cases hux : u = x
      · exact Or.inl hux
      · have : u ∈ A ∪ B := hAB ▸ ⟨hu, hux⟩
        exact Or.inr this
    · rintro (rfl | hu)
      · exact hx
      · have : u ∈ T \ {x} := hAB ▸ hu
        exact this.1
  refine ⟨fun v hv => ?_, fun v hv => ?_, ?_⟩
  · rw [dIn_eq, dIn_eq]
    congr 1; ext u
    simp only [mem_filter, mem_univ, true_and, Set.mem_insert_iff, hmem]
    constructor
    · rintro ⟨h | h | h, hadj⟩
      · exact ⟨Or.inl h, hadj⟩
      · exact ⟨Or.inr h, hadj⟩
      · exact absurd hadj (hnoadj v hv u h)
    · rintro ⟨h | h, hadj⟩
      · exact ⟨Or.inl h, hadj⟩
      · exact ⟨Or.inr (Or.inl h), hadj⟩
  · rw [dIn_eq, dIn_eq]
    congr 1; ext u
    simp only [mem_filter, mem_univ, true_and, Set.mem_insert_iff, hmem]
    constructor
    · rintro ⟨h | h | h, hadj⟩
      · exact ⟨Or.inl h, hadj⟩
      · exact absurd hadj.symm (hnoadj u h v hv)
      · exact ⟨Or.inr h, hadj⟩
    · rintro ⟨h | h, hadj⟩
      · exact ⟨Or.inl h, hadj⟩
      · exact ⟨Or.inr (Or.inr h), hadj⟩
  · rw [dIn_eq, dIn_eq, dIn_eq, ← card_union_of_disjoint]
    · congr 1; ext u
      simp only [mem_filter, mem_univ, true_and, Set.mem_insert_iff, hmem, mem_union]
      tauto
    · rw [Finset.disjoint_left]
      intro u h1 h2
      simp only [mem_filter, mem_univ, true_and, Set.mem_insert_iff] at h1 h2
      have hux : u ≠ x := (G.ne_of_adj h1.2).symm
      rcases h1.1 with h | h
      · exact hux h
      rcases h2.1 with h' | h'
      · exact hux h'
      exact Set.disjoint_left.1 hdisj h h'
end ErdosRubinTaylor
