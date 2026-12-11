-- Prove2me | solution 1 for Abuhlail2026.ex_4_6
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T01:11:35.097175+00:00
-- url     : https://prove2.me/submissions/c47d49b3-cbdc-4efd-a388-6937fe171e88

import Definitions.hex_93.hex_54.Def_Abuhlail2026_Defs
import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Lane165Abu2

open Abuhlail2026

theorem ex_4_6_165 :
    C4.IsCommutative ∧ C4.IsUnital ∧
      (∀ I, C4.IsIdeal I ↔ I = {0} ∨ I = {0, 3} ∨ I = {0, 2, 3} ∨ I = Set.univ) ∧
      (∀ I, C4.IsKIdeal I ↔ I = {0} ∨ I = Set.univ) ∧ C4.IsBiNucleus ∧
      C4.IsStronglyIrreducible {0} ∧ C4.IsKMaximal {0} ∧ ¬ C4.IsMaximal {0} := by
  have hsub16 : ∀ I : Set (Fin 4),
      I = ∅ ∨ I = {0} ∨ I = {0, 1} ∨ I = {0, 2} ∨ I = {0, 3} ∨ I = {0, 1, 2} ∨ I = {0, 1, 3} ∨ I = {0, 2, 3} ∨ I = ({0, 1, 2, 3} : Set (Fin 4)) ∨ I = {1} ∨ I = {1, 2} ∨ I = {1, 3} ∨ I = {1, 2, 3} ∨ I = {2} ∨ I = {2, 3} ∨ I = {3} := by
    intro I
    by_cases h0 : (0 : Fin 4) ∈ I <;> by_cases h1 : (1 : Fin 4) ∈ I <;> by_cases h2 : (2 : Fin 4) ∈ I <;> by_cases h3 : (3 : Fin 4) ∈ I
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))
      ext x; fin_cases x <;> simp_all
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
      ext x; fin_cases x <;> simp_all
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))
      ext x; fin_cases x <;> simp_all
    · refine Or.inr (Or.inr (Or.inl ?_))
      ext x; fin_cases x <;> simp_all
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))
      ext x; fin_cases x <;> simp_all
    · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      ext x; fin_cases x <;> simp_all
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
      ext x; fin_cases x <;> simp_all
    · refine Or.inr (Or.inl ?_)
      ext x; fin_cases x <;> simp_all
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))))
      ext x; fin_cases x <;> simp_all
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))
      ext x; fin_cases x <;> simp_all
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))))
      ext x; fin_cases x <;> simp_all
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))
      ext x; fin_cases x <;> simp_all
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))))))
      ext x; fin_cases x <;> simp_all
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))))))
      ext x; fin_cases x <;> simp_all
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (?_)))))))))))))))
      ext x; fin_cases x <;> simp_all
    · refine Or.inl ?_
      ext x; fin_cases x <;> simp_all
  have hid0 : C4.IsIdeal ({0} : Set (Fin 4)) := by
    refine ⟨⟨0, by simp⟩, ?_, ?_⟩
    · intro a ha b hb
      simp only [Set.mem_singleton_iff] at ha hb ⊢
      rw [ha, hb]; decide
    · intro s a ha
      simp only [Set.mem_singleton_iff] at ha
      rw [ha]
      fin_cases s <;> decide
  have hid03 : C4.IsIdeal ({0, 3} : Set (Fin 4)) := by
    refine ⟨⟨0, by simp⟩, ?_, ?_⟩
    · intro a ha b hb
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
    · intro s a ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl <;> fin_cases s <;> decide
  have hid023 : C4.IsIdeal ({0, 2, 3} : Set (Fin 4)) := by
    refine ⟨⟨0, by simp⟩, ?_, ?_⟩
    · intro a ha b hb
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide
    · intro s a ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl | rfl <;> fin_cases s <;> decide
  have hidU : C4.IsIdeal (Set.univ : Set (Fin 4)) := by
    refine ⟨⟨0, by simp⟩, fun a _ b _ => Set.mem_univ _, fun s a _ => ⟨Set.mem_univ _, Set.mem_univ _⟩⟩
  have hideal : ∀ I, C4.IsIdeal I ↔ I = {0} ∨ I = {0, 3} ∨ I = {0, 2, 3} ∨ I = Set.univ := by
    intro I
    rcases hsub16 I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun h => absurd h.1 Set.not_nonempty_empty, fun h => by
        rcases h with h | h | h | h <;> simp_all⟩
    · exact ⟨fun _ => Or.inl rfl, fun _ => hid0⟩
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · exfalso
        have h2 := (h.2.2 3 1 (by simp)).1
        have h3 : C4.mul (3 : Fin 4) 1 = 3 := by decide
        rw [h3] at h2; simp at h2
      · rcases h with h | h | h | h
        · exfalso
          have hx : (1:Fin 4) ∈ ({0, 1}:Set (Fin 4)) := by simp
          rw [h] at hx
          simp at hx
        · exfalso
          have hx : (1:Fin 4) ∈ ({0, 1}:Set (Fin 4)) := by simp
          rw [h] at hx
          simp at hx
        · exfalso
          have hx : (1:Fin 4) ∈ ({0, 1}:Set (Fin 4)) := by simp
          rw [h] at hx
          simp at hx
        · exfalso
          have hx : (2:Fin 4) ∈ (Set.univ:Set (Fin 4)) := Set.mem_univ 2
          rw [← h] at hx
          simp at hx
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · exfalso
        have h2 := (h.2.2 3 2 (by simp)).1
        have h3 : C4.mul (3 : Fin 4) 2 = 3 := by decide
        rw [h3] at h2; simp at h2
      · rcases h with h | h | h | h
        · exfalso
          have hx : (2:Fin 4) ∈ ({0, 2}:Set (Fin 4)) := by simp
          rw [h] at hx
          simp at hx
        · exfalso
          have hx : (2:Fin 4) ∈ ({0, 2}:Set (Fin 4)) := by simp
          rw [h] at hx
          simp at hx
        · exfalso
          have hx : (3:Fin 4) ∈ ({0, 2, 3}:Set (Fin 4)) := by simp
          rw [← h] at hx
          simp at hx
        · exfalso
          have hx : (1:Fin 4) ∈ (Set.univ:Set (Fin 4)) := Set.mem_univ 1
          rw [← h] at hx
          simp at hx
    · exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => hid03⟩
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · exfalso
        have h2 := (h.2.2 3 1 (by simp)).1
        have h3 : C4.mul (3 : Fin 4) 1 = 3 := by decide
        rw [h3] at h2; simp at h2
      · rcases h with h | h | h | h
        · exfalso
          have hx : (1:Fin 4) ∈ ({0, 1, 2}:Set (Fin 4)) := by simp
          rw [h] at hx
          simp at hx
        · exfalso
          have hx : (1:Fin 4) ∈ ({0, 1, 2}:Set (Fin 4)) := by simp
          rw [h] at hx
          simp at hx
        · exfalso
          have hx : (1:Fin 4) ∈ ({0, 1, 2}:Set (Fin 4)) := by simp
          rw [h] at hx
          simp at hx
        · exfalso
          have hx : (3:Fin 4) ∈ (Set.univ:Set (Fin 4)) := Set.mem_univ 3
          rw [← h] at hx
          simp at hx
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · exfalso
        have h2 := (h.2.2 2 1 (by simp)).1
        have h3 : C4.mul (2 : Fin 4) 1 = 2 := by decide
        rw [h3] at h2; simp at h2
      · rcases h with h | h | h | h
        · exfalso
          have hx : (1:Fin 4) ∈ ({0, 1, 3}:Set (Fin 4)) := by simp
          rw [h] at hx
          simp at hx
        · exfalso
          have hx : (1:Fin 4) ∈ ({0, 1, 3}:Set (Fin 4)) := by simp
          rw [h] at hx
          simp at hx
        · exfalso
          have hx : (1:Fin 4) ∈ ({0, 1, 3}:Set (Fin 4)) := by simp
          rw [h] at hx
          simp at hx
        · exfalso
          have hx : (2:Fin 4) ∈ (Set.univ:Set (Fin 4)) := Set.mem_univ 2
          rw [← h] at hx
          simp at hx
    · exact ⟨fun _ => Or.inr (Or.inr (Or.inl rfl)), fun _ => hid023⟩
    · have hUeq : ({0, 1, 2, 3} : Set (Fin 4)) = Set.univ := by ext x; fin_cases x <;> simp
      exact ⟨fun _ => Or.inr (Or.inr (Or.inr hUeq)), fun _ => hUeq ▸ hidU⟩
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · exfalso
        have h2 := (h.2.2 3 1 (by simp)).1
        have h3 : C4.mul (3 : Fin 4) 1 = 3 := by decide
        rw [h3] at h2; simp at h2
      · rcases h with h | h | h | h
        · exfalso
          have hx : (1:Fin 4) ∈ ({1}:Set (Fin 4)) := by simp
          rw [h] at hx
          simp at hx
        · exfalso
          have hx : (1:Fin 4) ∈ ({1}:Set (Fin 4)) := by simp
          rw [h] at hx
          simp at hx
        · exfalso
          have hx : (1:Fin 4) ∈ ({1}:Set (Fin 4)) := by simp
          rw [h] at hx
          simp at hx
        · exfalso
          have hx : (0:Fin 4) ∈ (Set.univ:Set (Fin 4)) := Set.mem_univ 0
          rw [← h] at hx
          simp at hx
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · exfalso
        have h2 := (h.2.2 3 1 (by simp)).1
        have h3 : C4.mul (3 : Fin 4) 1 = 3 := by decide
        rw [h3] at h2; simp at h2
      · rcases h with h | h | h | h
        · exfalso
          have hx : (1:Fin 4) ∈ ({1, 2}:Set (Fin 4)) := by simp
          rw [h] at hx
          simp at hx
        · exfalso
          have hx : (1:Fin 4) ∈ ({1, 2}:Set (Fin 4)) := by simp
          rw [h] at hx
          simp at hx
        · exfalso
          have hx : (1:Fin 4) ∈ ({1, 2}:Set (Fin 4)) := by simp
          rw [h] at hx
          simp at hx
        · exfalso
          have hx : (0:Fin 4) ∈ (Set.univ:Set (Fin 4)) := Set.mem_univ 0
          rw [← h] at hx
          simp at hx
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · exfalso
        have h2 := (h.2.2 2 1 (by simp)).1
        have h3 : C4.mul (2 : Fin 4) 1 = 2 := by decide
        rw [h3] at h2; simp at h2
      · rcases h with h | h | h | h
        · exfalso
          have hx : (1:Fin 4) ∈ ({1, 3}:Set (Fin 4)) := by simp
          rw [h] at hx
          simp at hx
        · exfalso
          have hx : (1:Fin 4) ∈ ({1, 3}:Set (Fin 4)) := by simp
          rw [h] at hx
          simp at hx
        · exfalso
          have hx : (1:Fin 4) ∈ ({1, 3}:Set (Fin 4)) := by simp
          rw [h] at hx
          simp at hx
        · exfalso
          have hx : (0:Fin 4) ∈ (Set.univ:Set (Fin 4)) := Set.mem_univ 0
          rw [← h] at hx
          simp at hx
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · exfalso
        have h2 := (h.2.2 0 1 (by simp)).1
        have h3 : C4.mul (0 : Fin 4) 1 = 0 := by decide
        rw [h3] at h2; simp at h2
      · rcases h with h | h | h | h
        · exfalso
          have hx : (1:Fin 4) ∈ ({1, 2, 3}:Set (Fin 4)) := by simp
          rw [h] at hx
          simp at hx
        · exfalso
          have hx : (1:Fin 4) ∈ ({1, 2, 3}:Set (Fin 4)) := by simp
          rw [h] at hx
          simp at hx
        · exfalso
          have hx : (1:Fin 4) ∈ ({1, 2, 3}:Set (Fin 4)) := by simp
          rw [h] at hx
          simp at hx
        · exfalso
          have hx : (0:Fin 4) ∈ (Set.univ:Set (Fin 4)) := Set.mem_univ 0
          rw [← h] at hx
          simp at hx
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · exfalso
        have h2 := (h.2.2 3 2 (by simp)).1
        have h3 : C4.mul (3 : Fin 4) 2 = 3 := by decide
        rw [h3] at h2; simp at h2
      · rcases h with h | h | h | h
        · exfalso
          have hx : (2:Fin 4) ∈ ({2}:Set (Fin 4)) := by simp
          rw [h] at hx
          simp at hx
        · exfalso
          have hx : (2:Fin 4) ∈ ({2}:Set (Fin 4)) := by simp
          rw [h] at hx
          simp at hx
        · exfalso
          have hx : (0:Fin 4) ∈ ({0, 2, 3}:Set (Fin 4)) := by simp
          rw [← h] at hx
          simp at hx
        · exfalso
          have hx : (0:Fin 4) ∈ (Set.univ:Set (Fin 4)) := Set.mem_univ 0
          rw [← h] at hx
          simp at hx
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · exfalso
        have h2 := (h.2.2 0 2 (by simp)).1
        have h3 : C4.mul (0 : Fin 4) 2 = 0 := by decide
        rw [h3] at h2; simp at h2
      · rcases h with h | h | h | h
        · exfalso
          have hx : (2:Fin 4) ∈ ({2, 3}:Set (Fin 4)) := by simp
          rw [h] at hx
          simp at hx
        · exfalso
          have hx : (2:Fin 4) ∈ ({2, 3}:Set (Fin 4)) := by simp
          rw [h] at hx
          simp at hx
        · exfalso
          have hx : (0:Fin 4) ∈ ({0, 2, 3}:Set (Fin 4)) := by simp
          rw [← h] at hx
          simp at hx
        · exfalso
          have hx : (0:Fin 4) ∈ (Set.univ:Set (Fin 4)) := Set.mem_univ 0
          rw [← h] at hx
          simp at hx
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · exfalso
        have h2 := (h.2.2 0 3 (by simp)).1
        have h3 : C4.mul (0 : Fin 4) 3 = 0 := by decide
        rw [h3] at h2; simp at h2
      · rcases h with h | h | h | h
        · exfalso
          have hx : (3:Fin 4) ∈ ({3}:Set (Fin 4)) := by simp
          rw [h] at hx
          simp at hx
        · exfalso
          have hx : (0:Fin 4) ∈ ({0, 3}:Set (Fin 4)) := by simp
          rw [← h] at hx
          simp at hx
        · exfalso
          have hx : (0:Fin 4) ∈ ({0, 2, 3}:Set (Fin 4)) := by simp
          rw [← h] at hx
          simp at hx
        · exfalso
          have hx : (0:Fin 4) ∈ (Set.univ:Set (Fin 4)) := Set.mem_univ 0
          rw [← h] at hx
          simp at hx
  -- subClosures of the four ideals
  have hsc0 : C4.subClosure ({0} : Set (Fin 4)) = {0} := by
    ext s
    constructor
    · intro hs
      obtain ⟨a, ha, a', ha', h⟩ := hs
      simp only [Set.mem_singleton_iff] at ha ha'
      rw [ha, ha'] at h
      fin_cases s
      · simp
      · have hne : C4.add (1 : Fin 4) 0 ≠ 0 := by decide
        exact absurd h hne
      · have hne : C4.add (2 : Fin 4) 0 ≠ 0 := by decide
        exact absurd h hne
      · have hne : C4.add (3 : Fin 4) 0 ≠ 0 := by decide
        exact absurd h hne
    · intro hs
      simp only [Set.mem_singleton_iff] at hs
      rw [hs]
      exact ⟨0, by simp, 0, by simp, by decide⟩
  have hscU : ∀ I : Set (Fin 4), I.Nonempty → (3 : Fin 4) ∈ I → C4.subClosure I = Set.univ := by
    intro I hne h3I
    ext s
    constructor
    · intro _; exact Set.mem_univ s
    · intro _
      exact ⟨3, h3I, 3, h3I, by fin_cases s <;> decide⟩
  have hsc03 : C4.subClosure ({0, 3} : Set (Fin 4)) = Set.univ :=
    hscU {0, 3} ⟨0, by simp⟩ (by simp)
  have hsc023 : C4.subClosure ({0, 2, 3} : Set (Fin 4)) = Set.univ :=
    hscU {0, 2, 3} ⟨0, by simp⟩ (by simp)
  have hkideal : ∀ I, C4.IsKIdeal I ↔ I = {0} ∨ I = Set.univ := by
    intro I
    constructor
    · intro h
      rcases (hideal I).mp h.1 with rfl | rfl | rfl | hU
      · exact Or.inl rfl
      · exfalso
        have h1 : (1 : Fin 4) ∈ C4.subClosure ({0, 3} : Set (Fin 4)) :=
          ⟨3, by simp, 3, by simp, by decide⟩
        have h2 := h.2.2 h1
        simp at h2
      · exfalso
        have h1 : (1 : Fin 4) ∈ C4.subClosure ({0, 2, 3} : Set (Fin 4)) :=
          ⟨3, by simp, 3, by simp, by decide⟩
        have h2 := h.2.2 h1
        simp at h2
      · exact Or.inr hU
    · rintro (rfl | rfl)
      · refine ⟨hid0, ⟨0, by simp⟩, ?_⟩
        intro s hs
        rw [hsc0] at hs
        exact hs
      · exact ⟨hidU, ⟨0, by simp⟩, fun _ _ => Set.mem_univ _⟩
  have hne0 : ({0} : Set (Fin 4)) ≠ Set.univ := by
    intro h
    have h1 : (1 : Fin 4) ∈ ({0} : Set (Fin 4)) := h.symm ▸ Set.mem_univ 1
    simp at h1
  refine ⟨?_, ⟨1, by decide⟩, hideal, hkideal, ?_, ?_, ?_, ?_⟩
  · intro a b
    fin_cases a <;> fin_cases b <;> decide
  · -- IsBiNucleus: check the 4x4 ideal pairs via hideal classification
    intro I J hI hJ
    have hscU' : C4.subClosure (Set.univ : Set (Fin 4)) = Set.univ :=
      hscU Set.univ ⟨0, by simp⟩ (Set.mem_univ 3)
    rcases (hideal I).mp hI with rfl | rfl | rfl | rfl <;>
      rcases (hideal J).mp hJ with rfl | rfl | rfl | rfl
    · rw [show ({0} : Set (Fin 4)) ∩ {0} = {0} from by ext x; simp, hsc0]; ext x; simp
    · rw [show ({0} : Set (Fin 4)) ∩ {0, 3} = {0} from by ext x; simp, hsc0, hsc03]; ext x; simp
    · rw [show ({0} : Set (Fin 4)) ∩ {0, 2, 3} = {0} from by ext x; simp, hsc0, hsc023]; ext x; simp
    · rw [show ({0} : Set (Fin 4)) ∩ Set.univ = {0} from by ext x; simp, hsc0, hscU']; ext x; simp
    · rw [show ({0, 3} : Set (Fin 4)) ∩ {0} = {0} from by ext x; simp, hsc03, hsc0]; ext x; simp
    · rw [show ({0, 3} : Set (Fin 4)) ∩ {0, 3} = {0, 3} from by ext x; simp, hsc03]; ext x; simp
    · rw [show ({0, 3} : Set (Fin 4)) ∩ {0, 2, 3} = {0, 3} from by ext x; fin_cases x <;> simp, hsc03, hsc023]; ext x; simp
    · rw [show ({0, 3} : Set (Fin 4)) ∩ Set.univ = {0, 3} from by ext x; simp, hsc03, hscU']; ext x; simp
    · rw [show ({0, 2, 3} : Set (Fin 4)) ∩ {0} = {0} from by ext x; simp, hsc023, hsc0]; ext x; simp
    · rw [show ({0, 2, 3} : Set (Fin 4)) ∩ {0, 3} = {0, 3} from by ext x; fin_cases x <;> simp, hsc023, hsc03]; ext x; simp
    · rw [show ({0, 2, 3} : Set (Fin 4)) ∩ {0, 2, 3} = {0, 2, 3} from by ext x; simp, hsc023]; ext x; simp
    · rw [show ({0, 2, 3} : Set (Fin 4)) ∩ Set.univ = {0, 2, 3} from by ext x; simp, hsc023, hscU']; ext x; simp
    · rw [show (Set.univ : Set (Fin 4)) ∩ {0} = {0} from by ext x; simp, hscU', hsc0]; ext x; simp
    · rw [show (Set.univ : Set (Fin 4)) ∩ {0, 3} = {0, 3} from by ext x; simp, hscU', hsc03]; ext x; simp
    · rw [show (Set.univ : Set (Fin 4)) ∩ {0, 2, 3} = {0, 2, 3} from by ext x; simp, hscU', hsc023]; ext x; simp
    · rw [show (Set.univ : Set (Fin 4)) ∩ Set.univ = Set.univ from by ext x; simp, hscU']; ext x; simp
  · -- IsStronglyIrreducible {0}
    refine ⟨hid0, hne0, ?_⟩
    intro I J hI hJ hsub
    rcases (hideal I).mp hI with rfl | rfl | rfl | rfl <;>
      rcases (hideal J).mp hJ with rfl | rfl | rfl | rfl
    · exact Or.inl (fun x hx => hx)
    · exact Or.inl (fun x hx => hx)
    · exact Or.inl (fun x hx => hx)
    · exact Or.inl (fun x hx => hx)
    · exact Or.inr (fun x hx => hx)
    · exfalso
      have h1 := hsub (show (3:Fin 4) ∈ ({0, 3}:Set (Fin 4)) ∩ {0, 3} from ⟨by simp, by simp⟩)
      simp at h1
    · exfalso
      have h1 := hsub (show (3:Fin 4) ∈ ({0, 3}:Set (Fin 4)) ∩ {0, 2, 3} from ⟨by simp, by simp⟩)
      simp at h1
    · exfalso
      have h1 := hsub (show (3:Fin 4) ∈ ({0, 3}:Set (Fin 4)) ∩ Set.univ from ⟨by simp, Set.mem_univ 3⟩)
      simp at h1
    · exact Or.inr (fun x hx => hx)
    · exfalso
      have h1 := hsub (show (3:Fin 4) ∈ ({0, 2, 3}:Set (Fin 4)) ∩ {0, 3} from ⟨by simp, by simp⟩)
      simp at h1
    · exfalso
      have h1 := hsub (show (3:Fin 4) ∈ ({0, 2, 3}:Set (Fin 4)) ∩ {0, 2, 3} from ⟨by simp, by simp⟩)
      simp at h1
    · exfalso
      have h1 := hsub (show (3:Fin 4) ∈ ({0, 2, 3}:Set (Fin 4)) ∩ Set.univ from ⟨by simp, Set.mem_univ 3⟩)
      simp at h1
    · exact Or.inr (fun x hx => hx)
    · exfalso
      have h1 := hsub (show (3:Fin 4) ∈ (Set.univ:Set (Fin 4)) ∩ {0, 3} from ⟨Set.mem_univ 3, by simp⟩)
      simp at h1
    · exfalso
      have h1 := hsub (show (3:Fin 4) ∈ (Set.univ:Set (Fin 4)) ∩ {0, 2, 3} from ⟨Set.mem_univ 3, by simp⟩)
      simp at h1
    · exfalso
      have h1 := hsub (show (3:Fin 4) ∈ (Set.univ:Set (Fin 4)) ∩ Set.univ from ⟨Set.mem_univ 3, Set.mem_univ 3⟩)
      simp at h1
  · refine ⟨(hkideal {0}).mpr (Or.inl rfl), hne0, ?_⟩
    intro K hK _
    exact (hkideal K).mp hK
  · intro hmax
    obtain ⟨_, _, hmax'⟩ := hmax
    have hsub : ({0} : Set (Fin 4)) ⊆ {0, 3} := by
      intro x hx
      simp only [Set.mem_singleton_iff] at hx
      rw [hx]
      simp
    rcases hmax' {0, 3} hid03 hsub with h | h
    · have h3 : (3 : Fin 4) ∈ ({0, 3} : Set (Fin 4)) := by simp
      rw [h] at h3
      simp at h3
    · have h1 : (1 : Fin 4) ∈ ({0, 3} : Set (Fin 4)) := h.symm ▸ Set.mem_univ 1
      simp at h1

end Lane165Abu2

theorem solution :
    Abuhlail2026.C4.IsCommutative ∧ Abuhlail2026.C4.IsUnital ∧
      (∀ I, Abuhlail2026.C4.IsIdeal I ↔ I = {0} ∨ I = {0, 3} ∨ I = {0, 2, 3} ∨ I = Set.univ) ∧
      (∀ I, Abuhlail2026.C4.IsKIdeal I ↔ I = {0} ∨ I = Set.univ) ∧ Abuhlail2026.C4.IsBiNucleus ∧
      Abuhlail2026.C4.IsStronglyIrreducible {0} ∧ Abuhlail2026.C4.IsKMaximal {0} ∧
      ¬ Abuhlail2026.C4.IsMaximal {0} :=
  Lane165Abu2.ex_4_6_165
