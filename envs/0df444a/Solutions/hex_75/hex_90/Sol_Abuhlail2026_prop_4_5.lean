-- Prove2me | solution 1 for Abuhlail2026.prop_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T01:21:51.028051+00:00
-- url     : https://prove2.me/submissions/5a07c943-086d-4132-b0ef-6639acfc1ddd

import Definitions.hex_93.hex_54.Def_Abuhlail2026_Defs
import Mathlib

set_option autoImplicit false

namespace Lane172AbuB

open Abuhlail2026

variable {S : Type*} (R : Demiring S)

theorem add4 (a b c d : S) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc a b (R.add c d), ← R.add_assoc b c d, R.add_comm b c,
    R.add_assoc c b d, ← R.add_assoc a c (R.add b d)]

theorem subset_subClosure_of_isIdeal {A : Set S} (hA : R.IsIdeal A) :
    A ⊆ R.subClosure A := by
  obtain ⟨hne, hadd, -⟩ := hA
  obtain ⟨a0, ha0⟩ := hne
  intro s hs
  exact ⟨a0, ha0, R.add s a0, hadd s hs a0 ha0, rfl⟩

theorem subClosure_mono {A B : Set S} (h : A ⊆ B) :
    R.subClosure A ⊆ R.subClosure B := by
  rintro s ⟨a, ha, a', ha', hh⟩
  exact ⟨a, h ha, a', h ha', hh⟩

theorem isIdeal_subClosure {A : Set S} (hA : R.IsIdeal A) :
    R.IsIdeal (R.subClosure A) := by
  obtain ⟨hne, hadd, habs⟩ := hA
  have hsub : A ⊆ R.subClosure A := subset_subClosure_of_isIdeal R ⟨hne, hadd, habs⟩
  refine ⟨hne.mono hsub, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨a1, ha1, a1', ha1', h1⟩ := hx
    obtain ⟨a2, ha2, a2', ha2', h2⟩ := hy
    refine ⟨R.add a1 a2, hadd a1 ha1 a2 ha2, R.add a1' a2', hadd a1' ha1' a2' ha2', ?_⟩
    rw [add4 R x y a1 a2, h1, h2]
  · intro s a ha
    obtain ⟨x, hx, x', hx', h⟩ := ha
    constructor
    · refine ⟨R.mul s x, (habs s x hx).1, R.mul s x', (habs s x' hx').1, ?_⟩
      rw [← R.left_distrib s a x, h]
    · refine ⟨R.mul x s, (habs s x hx).2, R.mul x' s, (habs s x' hx').2, ?_⟩
      rw [← R.right_distrib a x s, h]

theorem isSubtractive_subClosure {A : Set S} (hA : R.IsIdeal A) :
    R.IsSubtractive (R.subClosure A) := by
  obtain ⟨hne, hadd, habs⟩ := hA
  have hsub : A ⊆ R.subClosure A := subset_subClosure_of_isIdeal R ⟨hne, hadd, habs⟩
  refine ⟨hne.mono hsub, ?_⟩
  intro s hs
  obtain ⟨a, ha, a', ha', hh⟩ := hs
  obtain ⟨pp, hpp, pp', hpp', hp⟩ := ha
  obtain ⟨qq, hqq, qq', hqq', hq⟩ := ha'
  refine ⟨R.add pp' qq, hadd pp' hpp' qq hqq, R.add pp qq', hadd pp hpp qq' hqq', ?_⟩
  have e1 : R.add s (R.add pp' qq) = R.add (R.add s pp') qq := (R.add_assoc s pp' qq).symm
  have e2 : R.add s pp' = R.add a' pp := by
    calc R.add s pp' = R.add s (R.add a pp) := by rw [hp]
      _ = R.add (R.add s a) pp := (R.add_assoc s a pp).symm
      _ = R.add a' pp := by rw [hh]
  have e3 : R.add (R.add a' pp) qq = R.add (R.add a' qq) pp := by
    rw [R.add_assoc a' pp qq, R.add_comm pp qq, ← R.add_assoc a' qq pp]
  have e4 : R.add pp qq' = R.add qq' pp := R.add_comm pp qq'
  rw [e1, e2, e3, hq, e4]

theorem prop_4_5_proof (hB : R.IsBiNucleus) (P : Set S) :
    (R.IsStronglyKIrreducible P ↔ R.IsSubtractive P ∧ R.IsStronglyIrreducible P) ∧
      (R.IsKIrreducible P ↔ R.IsSubtractive P ∧ R.IsIrreducible P) := by
  have hsubClKI : ∀ {A : Set S}, R.IsIdeal A → R.IsKIdeal (R.subClosure A) :=
    fun hA => ⟨isIdeal_subClosure R hA, isSubtractive_subClosure R hA⟩
  have hmonoP : ∀ {A : Set S}, R.IsSubtractive P → A ⊆ P → R.subClosure A ⊆ P :=
    fun hP hAP => (subClosure_mono R hAP).trans hP.2
  constructor
  · constructor
    · intro hK
      have hPsub : R.IsSubtractive P := hK.1.2
      refine ⟨hPsub, hK.1.1, hK.2.1, ?_⟩
      intro I J hI hJ hIJ
      have hcap : R.subClosure I ∩ R.subClosure J ⊆ P := by
        rw [← hB I J hI hJ]
        exact hmonoP hPsub hIJ
      rcases hK.2.2 _ _ (hsubClKI hI) (hsubClKI hJ) hcap with h | h
      · exact Or.inl ((subset_subClosure_of_isIdeal R hI).trans h)
      · exact Or.inr ((subset_subClosure_of_isIdeal R hJ).trans h)
    · rintro ⟨hPsub, hPideal, hPne, hPstrong⟩
      refine ⟨⟨hPideal, hPsub⟩, hPne, ?_⟩
      intro I J hI hJ hIJ
      exact hPstrong I J hI.1 hJ.1 hIJ
  · constructor
    · intro hK
      have hPsub : R.IsSubtractive P := hK.1.2
      refine ⟨hPsub, hK.1.1, hK.2.1, ?_⟩
      intro I J hI hJ hIJ
      have hcap : R.subClosure I ∩ R.subClosure J = P := by
        rw [← hB I J hI hJ, hIJ]
        exact Set.Subset.antisymm hPsub.2 (subset_subClosure_of_isIdeal R hK.1.1)
      rcases hK.2.2 _ _ (hsubClKI hI) (hsubClKI hJ) hcap with h | h
      · left
        exact Set.Subset.antisymm ((subset_subClosure_of_isIdeal R hI).trans h.le) (hIJ ▸ Set.inter_subset_left)
      · right
        exact Set.Subset.antisymm ((subset_subClosure_of_isIdeal R hJ).trans h.le) (hIJ ▸ Set.inter_subset_right)
    · rintro ⟨hPsub, hPideal, hPne, hPirr⟩
      refine ⟨⟨hPideal, hPsub⟩, hPne, ?_⟩
      intro I J hI hJ hIJ
      exact hPirr I J hI.1 hJ.1 hIJ

theorem solution (hB : R.IsBiNucleus) (P : Set S) :
    (R.IsStronglyKIrreducible P ↔ R.IsSubtractive P ∧ R.IsStronglyIrreducible P) ∧
      (R.IsKIrreducible P ↔ R.IsSubtractive P ∧ R.IsIrreducible P) :=
  prop_4_5_proof R hB P

end Lane172AbuB

theorem solution {S : Type*} (R : Abuhlail2026.Demiring S) (hB : R.IsBiNucleus) (P : Set S) :
    (R.IsStronglyKIrreducible P ↔ R.IsSubtractive P ∧ R.IsStronglyIrreducible P) ∧
      (R.IsKIrreducible P ↔ R.IsSubtractive P ∧ R.IsIrreducible P) :=
  Lane172AbuB.solution R hB P

