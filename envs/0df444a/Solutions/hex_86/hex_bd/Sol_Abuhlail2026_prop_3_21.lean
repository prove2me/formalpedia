-- Prove2me | solution 1 for Abuhlail2026.prop_3_21
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T01:30:30.907908+00:00
-- url     : https://prove2.me/submissions/d98fa0ef-86a3-43e0-a6a3-83f01e4e3118

import Definitions.hex_93.hex_54.Def_Abuhlail2026_Defs
import Mathlib

set_option autoImplicit false

namespace Lane174Abu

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

theorem prop_3_21_proof :
    (R.IsKBounded → R.IsMaximalityTransferring) ∧
      (R.IsCoatomic → R.IsMaxSubtractive → R.IsMaximalityTransferring) := by
  have part1 : R.IsKBounded → R.IsMaximalityTransferring := by
    intro hKB m hm
    obtain ⟨hmKI, hmne, hmmax⟩ := hm
    refine ⟨hmKI.1, hmne, ?_⟩
    intro K hKI hsub
    by_cases hKuniv : K = Set.univ
    · exact Or.inr hKuniv
    · left
      have hI : R.IsIdeal (R.subClosure K) := isIdeal_subClosure R hKI
      have hsubCl : R.IsSubtractive (R.subClosure K) := isSubtractive_subClosure R hKI
      have hproper : R.subClosure K ≠ Set.univ := hKB K hKI hKuniv
      have hmK : m ⊆ R.subClosure K :=
        hsub.trans (subset_subClosure_of_isIdeal R hKI)
      rcases hmmax (R.subClosure K) ⟨hI, hsubCl⟩ hmK with h | h
      · exact Set.Subset.antisymm ((subset_subClosure_of_isIdeal R hKI).trans h.le) hsub
      · exact absurd h hproper
  have part2 : R.IsCoatomic → R.IsMaxSubtractive → R.IsMaximalityTransferring := by
    intro hCoa hMS m hm
    obtain ⟨hmKI, hmne, hmmax⟩ := hm
    refine ⟨hmKI.1, hmne, ?_⟩
    intro K hKI hsub
    by_cases hKuniv : K = Set.univ
    · exact Or.inr hKuniv
    · left
      obtain ⟨M, hMmax, hKM⟩ := hCoa K hKI hKuniv
      have hMKI : R.IsKIdeal M := ⟨hMmax.1, hMS M hMmax⟩
      have hmM : m ⊆ M := hsub.trans hKM
      rcases hmmax M hMKI hmM with h | h
      · exact Set.Subset.antisymm (hKM.trans h.le) hsub
      · exact absurd h hMmax.2.1
  exact ⟨part1, part2⟩

theorem solution :
    (R.IsKBounded → R.IsMaximalityTransferring) ∧
      (R.IsCoatomic → R.IsMaxSubtractive → R.IsMaximalityTransferring) :=
  prop_3_21_proof R

end Lane174Abu

theorem solution {S : Type*} (R : Abuhlail2026.Demiring S) :
    (R.IsKBounded → R.IsMaximalityTransferring) ∧
      (R.IsCoatomic → R.IsMaxSubtractive → R.IsMaximalityTransferring) :=
  Lane174Abu.solution R
