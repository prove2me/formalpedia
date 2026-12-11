-- Prove2me | solution 1 for Abuhlail2026.thm_2_14
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T02:06:24.124463+00:00
-- url     : https://prove2.me/submissions/aad1de74-352e-48f0-a569-9c2e412e8227

import Definitions.hex_93.hex_54.Def_Abuhlail2026_Defs
import Mathlib

set_option autoImplicit false

namespace Lane177Abu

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


/-- If `s ∈ subClosure P` and `subClosure P ⊆ P` then `s ∈ P`. -/
theorem mem_of_subClosure {P : Set S} {s : S} (hPsub : R.IsSubtractive P)
    (hs : s ∈ R.subClosure P) : s ∈ P := hPsub.2 hs

/-- Key lemma: if prod I J ⊆ P (P subtractive ideal) then prod (subCl I) (subCl J) ⊆ P. -/
theorem prod_subClosure_subset {P I J : Set S}
    (hP : R.IsKIdeal P) (hI : R.IsIdeal I) (hJ : R.IsIdeal J)
    (hprod : R.prod I J ⊆ P) :
    R.prod (R.subClosure I) (R.subClosure J) ⊆ P := by
  obtain ⟨hPid, hPsub⟩ := hP
  have hmem : ∀ {x y : S}, x ∈ R.subClosure I → y ∈ R.subClosure J → R.mul x y ∈ P := by
    intro x y hx hy
    obtain ⟨a, haI, a', ha'I, hxa⟩ := hx
    obtain ⟨b, hbJ, b', hb'J, hyb⟩ := hy
    have h1 : R.mul a' b ∈ P := hprod (Demiring.InProd.mul ha'I hbJ)
    have h2 : R.mul a b ∈ P := hprod (Demiring.InProd.mul haI hbJ)
    have h3 : R.mul a b' ∈ P := hprod (Demiring.InProd.mul haI hb'J)
    have h4 : R.mul a' b' ∈ P := hprod (Demiring.InProd.mul ha'I hb'J)
    have hxb : R.mul x b ∈ P := by
      apply mem_of_subClosure R hPsub (s := R.mul x b)
      refine ⟨R.mul a b, h2, R.mul a' b, h1, ?_⟩
      rw [← R.right_distrib, hxa]
    have hay : R.mul a y ∈ P := by
      apply mem_of_subClosure R hPsub (s := R.mul a y)
      refine ⟨R.mul a b, h2, R.mul a b', h3, ?_⟩
      rw [← R.left_distrib, hyb]
    have hrest : R.add (R.mul a y) (R.add (R.mul x b) (R.mul a b)) ∈ P :=
      hPid.2.1 _ hay _ (hPid.2.1 _ hxb _ h2)
    apply mem_of_subClosure R hPsub (s := R.mul x y)
    refine ⟨R.add (R.mul a y) (R.add (R.mul x b) (R.mul a b)), hrest, R.mul a' b', h4, ?_⟩
    have hexp : R.mul a' b' = R.add (R.add (R.mul x y) (R.mul x b)) (R.add (R.mul a y) (R.mul a b)) := by
      rw [← hxa, ← hyb, R.right_distrib x a (R.add y b), R.left_distrib x y b, R.left_distrib a y b]
    rw [hexp, ← R.add_assoc (R.mul x y) (R.mul a y) (R.add (R.mul x b) (R.mul a b)), add4 R (R.mul x y) (R.mul a y) (R.mul x b) (R.mul a b)]
  intro s hs
  induction hs with
  | mul hx hy => exact hmem hx hy
  | add hu hv ihu ihv => exact hPid.2.1 _ ihu _ ihv

theorem thm_2_14_proof {P : Set S} (hP : R.IsKIdeal P) :
    R.IsPrime P ↔ R.IsKPrime P := by
  obtain ⟨hPid, hPsub⟩ := hP
  constructor
  · intro hprime
    refine ⟨⟨hPid, hPsub⟩, hprime.2.1, fun I J hI hJ hprod => ?_⟩
    exact hprime.2.2 I J hI.1 hJ.1 hprod
  · intro hkprime
    refine ⟨hPid, hkprime.2.1, fun I J hI hJ hprod => ?_⟩
    have hkI : R.IsKIdeal (R.subClosure I) :=
      ⟨isIdeal_subClosure R hI, isSubtractive_subClosure R hI⟩
    have hkJ : R.IsKIdeal (R.subClosure J) :=
      ⟨isIdeal_subClosure R hJ, isSubtractive_subClosure R hJ⟩
    have hsub := prod_subClosure_subset R ⟨hPid, hPsub⟩ hI hJ hprod
    rcases hkprime.2.2 _ _ hkI hkJ hsub with h | h
    · left
      exact (subset_subClosure_of_isIdeal R hI).trans h
    · right
      exact (subset_subClosure_of_isIdeal R hJ).trans h

theorem thm_2_17_proof {P : Set S} (hP : R.IsKSemiprime P) :
    R.IsSemiprime P := by
  obtain ⟨hkPid, hPne, hksemi⟩ := hP
  obtain ⟨hPid, hPsub⟩ := hkPid
  refine ⟨hPid, hPne, fun I hI hII => ?_⟩
  have hkI : R.IsKIdeal (R.subClosure I) :=
    ⟨isIdeal_subClosure R hI, isSubtractive_subClosure R hI⟩
  have hsub := prod_subClosure_subset R ⟨hPid, hPsub⟩ hI hI hII
  exact (subset_subClosure_of_isIdeal R hI).trans (hksemi (R.subClosure I) hkI hsub)

theorem solution_aux_2_14 {P : Set S} (hP : R.IsKIdeal P) :
    R.IsPrime P ↔ R.IsKPrime P := thm_2_14_proof R hP

theorem solution_aux_2_17 {P : Set S} (hP : R.IsKSemiprime P) :
    R.IsSemiprime P := thm_2_17_proof R hP


end Lane177Abu

theorem solution {S : Type*} (R : Abuhlail2026.Demiring S) (P : Set S) (hP : R.IsKIdeal P) :
    R.IsPrime P ↔ R.IsKPrime P :=
  Lane177Abu.solution_aux_2_14 R hP
