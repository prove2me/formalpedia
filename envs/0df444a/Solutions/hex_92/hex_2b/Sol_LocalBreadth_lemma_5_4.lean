-- Prove2me | solution 1 for LocalBreadth.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:15:13.700153+00:00
-- url     : https://prove2.me/submissions/19083018-1035-4970-94ea-4acd21158d9a

import Mathlib.Topology.Bases
import Mathlib.Data.List.Chain
import Mathlib.Data.Int.Basic
import Definitions.hex_31.hex_85.Def_LocalBreadth_historyTopology

open scoped Topology

namespace LocalBreadth

/-- The invariant used in the proof: every point has a finite one-step test
contained in the set. This is the RHS of Lemma 5.4. -/
def IsNaiveOpen (X : Set (Set ℤ)) (U : Set (History X)) : Prop :=
  ∀ H ∈ U, ∃ F : Finset ℤ, (F : Set ℤ) ⊆ H.last ∧
    ∀ (M : Set ℤ) (hM : M ∈ X) (hlt : M ⊂ H.last),
      (F : Set ℤ) ⊆ M → H.snoc M hM hlt ∈ U

lemma isNaiveOpen_univ (X : Set (Set ℤ)) :
    IsNaiveOpen X (Set.univ : Set (History X)) := by
  intro H hH
  refine ⟨∅, ?_, ?_⟩
  · simp
  · intro M hM hlt hF
    simp

lemma isNaiveOpen_empty (X : Set (Set ℤ)) :
    IsNaiveOpen X (∅ : Set (History X)) := by
  intro H hH
  cases hH

lemma isNaiveOpen_inter (X : Set (Set ℤ)) {U V : Set (History X)}
    (hU : IsNaiveOpen X U) (hV : IsNaiveOpen X V) :
    IsNaiveOpen X (U ∩ V) := by
  intro H hH
  rcases hU H hH.1 with ⟨FU, hFU_last, hFU_step⟩
  rcases hV H hH.2 with ⟨FV, hFV_last, hFV_step⟩
  refine ⟨FU ∪ FV, ?_, ?_⟩
  · intro x hx
    simp only [Finset.coe_union, Set.mem_union] at hx
    rcases hx with hx | hx
    · exact hFU_last hx
    · exact hFV_last hx
  · intro M hM hlt hF
    constructor
    · apply hFU_step M hM hlt
      intro x hx
      exact hF (by
        simp only [Finset.coe_union, Set.mem_union]
        exact Or.inl hx)
    · apply hFV_step M hM hlt
      intro x hx
      exact hF (by
        simp only [Finset.coe_union, Set.mem_union]
        exact Or.inr hx)

lemma isNaiveOpen_sUnion (X : Set (Set ℤ)) {S : Set (Set (History X))}
    (hS : ∀ U ∈ S, IsNaiveOpen X U) :
    IsNaiveOpen X (⋃₀ S) := by
  intro H hH
  rw [Set.mem_sUnion] at hH
  rcases hH with ⟨U, hU, hHU⟩
  rcases hS U hU H hHU with ⟨F, hF_last, hF_step⟩
  refine ⟨F, hF_last, ?_⟩
  intro M hM hlt hF
  exact Set.mem_sUnion.mpr ⟨U, hU, hF_step M hM hlt hF⟩

/-- Every basic neighborhood satisfies the finite one-step test at its own point. -/
lemma basicSets_isNaiveOpen (X : Set (Set ℤ)) {U : Set (History X)}
    (hU : U ∈ basicSets X) : IsNaiveOpen X U := by
  rcases hU with ⟨H, f, hf, rfl⟩
  intro Γ hΓ
  refine ⟨f Γ, hf Γ, ?_⟩
  intro M hM hlt hF
  change Reach X f H Γ at hΓ
  change Reach X f H (Γ.snoc M hM hlt)
  exact Reach.step hΓ M hM hlt hF

/-- From a finite-test point, obtain a basic neighborhood contained in the set. -/
lemma exists_basicNhd_subset_of_isNaiveOpen (X : Set (Set ℤ))
    {U : Set (History X)} (hU : IsNaiveOpen X U)
    {H : History X} (hH : H ∈ U) :
    ∃ f : History X → Finset ℤ,
      IsTestRule X f ∧ H ∈ basicNhd X H f ∧ basicNhd X H f ⊆ U := by
  classical
  let f : History X → Finset ℤ := fun Γ =>
    if hΓ : Γ ∈ U then Classical.choose (hU Γ hΓ) else ∅
  have hf : IsTestRule X f := by
    intro Γ
    by_cases hΓ : Γ ∈ U
    · simpa [f, hΓ] using (Classical.choose_spec (hU Γ hΓ)).1
    · simp [f, hΓ]
  have hsub : ∀ K : History X, K ∈ U → basicNhd X K f ⊆ U := by
    intro K hK Γ hΓ
    change Reach X f K Γ at hΓ
    induction hΓ with
    | base => exact hK
    | @step Γ hΓ M hM hlt hF ih =>
        apply (Classical.choose_spec (hU Γ ih)).2 M hM hlt
        simpa [f, ih] using hF
  refine ⟨f, hf, ?_, hsub H hH⟩
  change Reach X f H H
  exact Reach.base

/-- Generated opens inherit the finite-test condition. -/
lemma isNaiveOpen_of_isOpen (X : Set (Set ℤ))
    {U : Set (History X)} (hU : IsOpen[historyTopology X] U) : IsNaiveOpen X U := by
  change TopologicalSpace.GenerateOpen (basicSets X) U at hU
  induction hU with
  | basic U hU => exact basicSets_isNaiveOpen X hU
  | univ => exact isNaiveOpen_univ X
  | inter U V hU hV ihU ihV => exact isNaiveOpen_inter X ihU ihV
  | sUnion S hS ih => exact isNaiveOpen_sUnion X ih

end LocalBreadth

open LocalBreadth

theorem solution (X : Set (Set ℤ)) (hne : X.Nonempty) (hc : X.Countable)
    (hinf : ∀ L ∈ X, L.Infinite) :
    @TopologicalSpace.IsTopologicalBasis (History X) (historyTopology X) (basicSets X) ∧
    ∀ U : Set (History X), IsOpen[historyTopology X] U ↔
      ∀ H ∈ U, ∃ F : Finset ℤ, (F : Set ℤ) ⊆ H.last ∧
        ∀ (M : Set ℤ) (hM : M ∈ X) (hlt : M ⊂ H.last),
          (F : Set ℤ) ⊆ M → H.snoc M hM hlt ∈ U := by
  classical
  letI : TopologicalSpace (History X) := historyTopology X
  have hopen : ∀ U ∈ basicSets X, IsOpen U := by
    intro U hU
    exact TopologicalSpace.isOpen_generateFrom_of_mem hU
  have hiff : ∀ U : Set (History X), IsOpen U ↔ IsNaiveOpen X U := by
    intro U
    constructor
    · exact isNaiveOpen_of_isOpen X
    · intro hU
      refine isOpen_iff_forall_mem_open.mpr ?_
      intro H hH
      rcases exists_basicNhd_subset_of_isNaiveOpen X hU hH with
        ⟨f, hf, hmem, hsub⟩
      exact ⟨basicNhd X H f, hsub, hopen _ ⟨H, f, hf, rfl⟩, hmem⟩
  constructor
  · refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds hopen ?_
    intro H U hH hU
    rcases exists_basicNhd_subset_of_isNaiveOpen X ((hiff U).mp hU) hH with
      ⟨f, hf, hmem, hsub⟩
    exact ⟨basicNhd X H f, ⟨H, f, hf, rfl⟩, hmem, hsub⟩
  · exact hiff

#print axioms solution
