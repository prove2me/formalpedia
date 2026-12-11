-- Prove2me | solution 1 for SunflowerBehrendV2.familyProduct_uniform_and_distinct
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:56:27.19077+00:00
-- url     : https://prove2.me/submissions/55fbe32b-0ea7-4c89-b4e7-11d4cbc2097e

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE
import Theorems.hex_c6.hex_4d.Thm_SunflowerBehrendV2_length_familyProduct
import Theorems.hex_89.hex_f4.Thm_SunflowerBehrendV2_mem_familyProduct
import Theorems.hex_4f.hex_6f.Thm_SunflowerBehrendV2_mem_shiftSet
import Theorems.hex_3c.hex_ec.Thm_SunflowerBehrendV2_nodup_append_disjoint
import Theorems.hex_a6.hex_d4.Thm_SunflowerBehrendV2_nodup_shiftSet

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution {U k l : Nat} {F G : List (List Nat)}
    (hFU : ∀ A ∈ F, ∀ x ∈ A, x < U)
    (hFk : AllUniform k F) (hGl : AllUniform l G)
    (hFdist : PairwiseDistinctSets F) (hGdist : PairwiseDistinctSets G) :
    (familyProduct U F G).length = F.length * G.length ∧
    AllUniform (k + l) (familyProduct U F G) ∧
    PairwiseDistinctSets (familyProduct U F G) := by
  refine ⟨length_familyProduct U F G, ?_, ?_⟩
  · intro S hS
    rcases mem_familyProduct.mp hS with ⟨A, hAF, B, hBG, rfl⟩
    have hA := hFk A hAF
    have hB := hGl B hBG
    refine ⟨nodup_append_disjoint hA.1 (nodup_shiftSet U hB.1) ?_, ?_⟩
    · intro x hxA hxB
      have h1 := hFU A hAF x hxA
      rcases mem_shiftSet.mp hxB with ⟨y, _, heq⟩
      omega
    · simp only [List.length_append, shiftSet, List.length_map, hA.2, hB.2]
  · -- PairwiseDistinctSets by induction on F
    have hdisj_eq : ∀ {A₁ A₂ B₁ B₂ : List Nat},
        (∀ x ∈ A₁, x < U) → (∀ x ∈ A₂, x < U) →
        setEq (A₁ ++ shiftSet U B₁) (A₂ ++ shiftSet U B₂) →
        setEq A₁ A₂ ∧ setEq B₁ B₂ := by
      intro A₁ A₂ B₁ B₂ h1 h2 heq
      constructor
      · intro x
        constructor
        · intro hx
          have hlt := h1 x hx
          have hmem := (heq x).mp (List.mem_append_left _ hx)
          rcases List.mem_append.mp hmem with hA₂ | hB₂
          · exact hA₂
          · rcases mem_shiftSet.mp hB₂ with ⟨y, _, hy⟩; omega
        · intro hx
          have hlt := h2 x hx
          have hmem := (heq x).mpr (List.mem_append_left _ hx)
          rcases List.mem_append.mp hmem with hA₁ | hB₁
          · exact hA₁
          · rcases mem_shiftSet.mp hB₁ with ⟨y, _, hy⟩; omega
      · intro y
        constructor
        · intro hy
          have hmem := (heq (y + U)).mp (List.mem_append_right _ (mem_shiftSet.mpr ⟨y, hy, rfl⟩))
          rcases List.mem_append.mp hmem with hA₂ | hB₂
          · have := h2 (y + U) hA₂; omega
          · rcases mem_shiftSet.mp hB₂ with ⟨z, hz, hzy⟩
            have : z = y := by omega
            subst this; exact hz
        · intro hy
          have hmem := (heq (y + U)).mpr (List.mem_append_right _ (mem_shiftSet.mpr ⟨y, hy, rfl⟩))
          rcases List.mem_append.mp hmem with hA₁ | hB₁
          · have := h1 (y + U) hA₁; omega
          · rcases mem_shiftSet.mp hB₁ with ⟨z, hz, hzy⟩
            have : z = y := by omega
            subst this; exact hz
    have hpd_append : ∀ {L₁ L₂ : List (List Nat)},
        PairwiseDistinctSets L₁ → PairwiseDistinctSets L₂ →
        (∀ X ∈ L₁, ∀ Y ∈ L₂, ¬ setEq X Y) → PairwiseDistinctSets (L₁ ++ L₂) := by
      intro L₁ L₂ h1 h2 hcross
      induction L₁ with
      | nil => simpa using h2
      | cons X rest ih =>
          simp only [List.cons_append, PairwiseDistinctSets]
          refine ⟨?_, ih h1.2 (fun A hA B hB => hcross A (List.mem_cons_of_mem X hA) B hB)⟩
          intro Y hY
          rcases List.mem_append.mp hY with hY1 | hY2
          · exact h1.1 Y hY1
          · exact hcross X (List.mem_cons_self ..) Y hY2
    induction F with
    | nil => trivial
    | cons A rest ih =>
        simp only [familyProduct, List.flatMap_cons]
        have hA_U : ∀ x ∈ A, x < U := hFU A (List.mem_cons_self ..)
        have hrest_U : ∀ A' ∈ rest, ∀ x ∈ A', x < U := fun A' hA' => hFU A' (List.mem_cons_of_mem A hA')
        have hrow : PairwiseDistinctSets (G.map (fun B => A ++ shiftSet U B)) := by
          clear ih hFk hGl hFdist hrest_U
          induction G with
          | nil => trivial
          | cons B bs ihG =>
              simp only [List.map_cons, PairwiseDistinctSets]
              refine ⟨?_, ihG hGdist.2⟩
              intro S hS heq
              rcases List.mem_map.mp hS with ⟨B', hB', rfl⟩
              exact hGdist.1 B' hB' (hdisj_eq hA_U hA_U heq).2
        have htail := ih hrest_U (fun X hX => hFk X (List.mem_cons_of_mem A hX)) hFdist.2
        apply hpd_append hrow htail
        intro X hX Y hY heq
        rcases List.mem_map.mp hX with ⟨B₁, _, rfl⟩
        rcases mem_familyProduct.mp hY with ⟨A₂, hA₂, B₂, _, rfl⟩
        exact hFdist.1 A₂ hA₂ (hdisj_eq hA_U (hrest_U A₂ hA₂) heq).1
